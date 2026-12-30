/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.Set.Finite.Basic
import CollatzAnalytic.GeneralPeriodicBlockCentreBase
import CollatzAnalytic.TwoLogWuPadeKappa9
import CollatzAnalytic.ZeroZeroFreeMimNoSchlickeweiBase

/-!
# Unconditional `0`-Axiom Pillai Spacer `(P₁^L, Q₁, P₂^M, Q₂)` Dual Equations & Finiteness (`W88-C3`)

Proves without axioms (`0` axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides) exact dual elimination equations and effective finiteness for all positive
`(P₁^L, Q₁, P₂^M, Q₂)` cycles with ascending `P₁`, descending `P₂`, and arbitrary finite spacer
blocks `Q₁, Q₂`, closing `D > 0`, `D < 0`, and vanishing-bracket branches without requiring
`x₀ = x_min`.
-/

namespace CollatzAnalytic.PillaiSpacerDualDivisibilityBase

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.GeneralPeriodicBlockCentreBase
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.ZeroZeroFreeMimNoSchlickeweiBase

/-! ## 1. Exact Closed-Form Dual Equations (`0` Axioms) -/

/-- Exact `2`-adic and `3`-adic Pillai dual equations for a 4-segment spacer cycle
`(P₁^L, Q₁, P₂^M, Q₂)` starting at `x0`. -/
theorem pillai_spacer_dual_equations_exact
    (c : ℤ) (P1 Q1 P2 Q2 : List Bool) (L M : ℕ) (x0 y1 y2 z1 : ℤ)
    (h1 : let E1 := (3 : ℤ) ^ blockOnes P1 - (2 : ℤ) ^ P1.length
      (2 : ℤ) ^ (P1.length * L) * (E1 * y1 + c * blockCarry P1) =
        (3 : ℤ) ^ (blockOnes P1 * L) * (E1 * x0 + c * blockCarry P1))
    (hq1 : (2 : ℤ) ^ Q1.length * y2 = (3 : ℤ) ^ blockOnes Q1 * y1 + c * blockCarry Q1)
    (h2 : let D2 := (2 : ℤ) ^ P2.length - (3 : ℤ) ^ blockOnes P2
      (2 : ℤ) ^ (P2.length * M) * (D2 * z1 - c * blockCarry P2) =
        (3 : ℤ) ^ (blockOnes P2 * M) * (D2 * y2 - c * blockCarry P2))
    (hq2 : (2 : ℤ) ^ Q2.length * x0 = (3 : ℤ) ^ blockOnes Q2 * z1 + c * blockCarry Q2) :
    let E1 := (3 : ℤ) ^ blockOnes P1 - (2 : ℤ) ^ P1.length
    let D2 := (2 : ℤ) ^ P2.length - (3 : ℤ) ^ blockOnes P2
    let X1 := (2 : ℤ) ^ (P1.length * L); let Y1 := (3 : ℤ) ^ (blockOnes P1 * L)
    let X2 := (2 : ℤ) ^ (P2.length * M); let Y2 := (3 : ℤ) ^ (blockOnes P2 * M)
    let Xq1 := (2 : ℤ) ^ Q1.length; let Yq1 := (3 : ℤ) ^ blockOnes Q1
    let Xq2 := (2 : ℤ) ^ Q2.length; let Yq2 := (3 : ℤ) ^ blockOnes Q2
    let C1 := blockCarry P1; let C2 := blockCarry P2
    let K1 := blockCarry Q1; let K2 := blockCarry Q2
    let D := X1 * Xq1 * X2 * Xq2 - Y1 * Yq1 * Y2 * Yq2
    let B2 := D2 * K2 + Yq2 * C2
    D * D2 * (E1 * x0 + c * C1) =
      c * X1 * (X2 * Xq1 * (C1 * D2 * Xq2 + C2 * E1 * Yq2 + D2 * E1 * K2) -
        Y2 * Yq2 * (C1 * D2 * Yq1 + C2 * E1 * Xq1 - D2 * E1 * K1)) ∧
    E1 * D * (Xq2 * D2 * x0 - c * B2) =
      c * Y2 * Yq2 * (Y1 * Yq1 * (D2 * E1 * K2 + E1 * Yq2 * C2 + D2 * Xq2 * C1) -
        X1 * Xq2 * (D2 * Yq1 * C1 + E1 * Xq1 * C2 - D2 * E1 * K1)) := by
  dsimp only at h1 h2 ⊢
  set E1 := (3 : ℤ) ^ blockOnes P1 - (2 : ℤ) ^ P1.length
  set D2 := (2 : ℤ) ^ P2.length - (3 : ℤ) ^ blockOnes P2
  set X1 := (2 : ℤ) ^ (P1.length * L); set Y1 := (3 : ℤ) ^ (blockOnes P1 * L)
  set X2 := (2 : ℤ) ^ (P2.length * M); set Y2 := (3 : ℤ) ^ (blockOnes P2 * M)
  set Xq1 := (2 : ℤ) ^ Q1.length; set Yq1 := (3 : ℤ) ^ blockOnes Q1
  set Xq2 := (2 : ℤ) ^ Q2.length; set Yq2 := (3 : ℤ) ^ blockOnes Q2
  set C1 := blockCarry P1; set C2 := blockCarry P2
  set K1 := blockCarry Q1; set K2 := blockCarry Q2
  have h1E : E1 * (X1 * y1) = Y1 * (E1 * x0 + c * C1) - c * X1 * C1 := by linarith
  have hq1E : E1 * (Xq1 * X1 * y2) = Yq1 * (E1 * (X1 * y1)) + c * E1 * X1 * K1 := by
    have := congrArg (fun z => E1 * X1 * z) hq1; linarith
  have hy2 : E1 * X1 * Xq1 * (D2 * y2 - c * C2) =
      D2 * Yq1 * Y1 * (E1 * x0 + c * C1) -
        c * X1 * (C1 * D2 * Yq1 + C2 * E1 * Xq1 - D2 * E1 * K1) := by
    have := congrArg (fun z => D2 * z) hq1E
    rw [h1E] at this; linarith
  have hz1 : E1 * X1 * Xq1 * X2 * (D2 * z1 - c * C2) =
      Y2 * D2 * Yq1 * Y1 * (E1 * x0 + c * C1) -
        c * X1 * Y2 * (C1 * D2 * Yq1 + C2 * E1 * Xq1 - D2 * E1 * K1) := by
    have h2m := congrArg (fun z => E1 * X1 * Xq1 * z) h2
    have hy2m := congrArg (fun z => Y2 * z) hy2
    linarith
  have hcomb : E1 * X1 * Xq1 * X2 * (Xq2 * D2 * x0 - c * (D2 * K2 + Yq2 * C2)) =
      Yq2 * Y2 * D2 * Yq1 * Y1 * (E1 * x0 + c * C1) -
        c * X1 * Y2 * Yq2 * (C1 * D2 * Yq1 + C2 * E1 * Xq1 - D2 * E1 * K1) := by
    have hq2m := congrArg (fun z => E1 * X1 * Xq1 * X2 * D2 * z) hq2
    have hz1m := congrArg (fun z => Yq2 * z) hz1
    linarith
  constructor
  · by_cases hE1z : E1 = 0
    · have hp1z : P1.length = 0 := by
        by_contra hne
        have h2e : ((2 : ℤ) ^ P1.length) % 2 = 0 := by
          obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hne; rw [hs, pow_succ']; omega
        have h3o : ((3 : ℤ) ^ blockOnes P1) % 2 = 1 := by
          induction blockOnes P1 with | zero => norm_num | succ n ih => rw [pow_succ']; omega
        dsimp [E1] at hE1z; omega
      have hP1e : P1 = [] := List.eq_nil_of_length_eq_zero hp1z
      subst hP1e
      dsimp only [C1, E1]; simp [blockCarry, blockOnes]
    · have hq2D : X2 * Xq2 * D2 * (E1 * x0 + c * C1) =
          Yq2 * Y2 * E1 * (D2 * y2 - c * C2) +
            c * X2 * (C1 * D2 * Xq2 + C2 * E1 * Yq2 + D2 * E1 * K2) := by
        have hm1 := congrArg (fun z => E1 * X2 * D2 * z) hq2
        have hm2 := congrArg (fun z => E1 * Yq2 * z) h2
        linear_combination hm1 + hm2
      apply mul_left_cancel₀ hE1z
      have hm3 := congrArg (fun z => E1 * X1 * Xq1 * z) hq2D
      have hm4 := congrArg (fun z => E1 * Yq2 * Y2 * z) hy2
      linear_combination hm3 + hm4
  · linear_combination Xq2 * hcomb

/-! ## 2. Clean Opaque-Parameter Helpers for Spacer Finiteness -/

private lemma one_le_m1_of_asc {P : List Bool} (h : IsAscendingBlock P) : 1 ≤ blockOnes P := by
  by_contra hz
  have hlt := h.2; rw [show blockOnes P = 0 by omega, pow_zero] at hlt
  have : 2 ≤ 2 ^ P.length := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) h.1
  omega

private lemma one_le_p2_of_desc {P : List Bool} (h : IsDescendingBlock P) : 1 ≤ P.length := by
  by_contra hz
  have hlt := h.2; rw [show P.length = 0 by omega, pow_zero] at hlt
  have : 3 ≤ 3 ^ blockOnes P := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) h.1
  omega

private lemma pow_int_le_explicit_of_poly_bound {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m)
    {Ks K0 C_big : ℝ} (hKs : 1 ≤ Ks) (hK0 : 0 ≤ K0) (hC : 1 ≤ C_big) :
    ∃ L_max : ℕ, ∀ L : ℕ, 1 ≤ L →
      (b : ℝ) ^ (m * L) ≤ C_big * (Ks * (L : ℝ) + K0) ^ (9 : ℕ) → L ≤ L_max := by
  have hb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  set A_c : ℝ := (Real.log C_big + 9 * Real.log (Ks + K0 + 1)) / Real.log (b : ℝ)
  set B_c : ℝ := max 1 (9 / Real.log (b : ℝ))
  have hAc_nn : 0 ≤ A_c :=
    div_nonneg (add_nonneg (Real.log_nonneg hC)
      (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))) hb_pos.le
  have hBc_ge1 : 1 ≤ B_c := le_max_left _ _
  refine ⟨Nat.ceil (2 * A_c + 1 + 2 * B_c * Real.log (2 * B_c)), fun L hL hbd => ?_⟩
  have hlin_arg : Ks * (L : ℝ) + K0 ≤ (Ks + K0 + 1) * ((L + 1 : ℕ) : ℝ) := by
    have hLR : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    push_cast; nlinarith
  have hbd2 : (b : ℝ) ^ (m * L) ≤ C_big * (Ks + K0 + 1) ^ (9 : ℕ) * ((L + 1 : ℕ) : ℝ) ^ (9 : ℕ) := by
    have hpow := pow_le_pow_left₀ (by positivity) hlin_arg 9
    rw [mul_pow] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (by linarith : 0 ≤ C_big)
    exact hbd.trans (hmul.trans_eq (by ring))
  have hl := Real.log_le_log (by positivity) hbd2
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
  have hL_le_mL : (L : ℝ) * Real.log (b : ℝ) ≤ ((m * L : ℕ) : ℝ) * Real.log (b : ℝ) := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_mul_of_pos_left L hm) hb_pos.le
  have hlogL : (L : ℝ) ≤ A_c + B_c * Real.log ((L + 1 : ℕ) : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right (hL_le_mL.trans hl) hb_pos.le
    rw [mul_div_cancel_right₀ _ hb_pos.ne'] at hdiv
    have hlogL_nn : 0 ≤ Real.log ((L + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (Nat.succ_pos L))
    have hB_le : 9 / Real.log (b : ℝ) ≤ B_c := le_max_right _ _
    have hrhs : (Real.log C_big + 9 * Real.log (Ks + K0 + 1) + 9 * Real.log ((L + 1 : ℕ) : ℝ)) / Real.log (b : ℝ) =
        A_c + (9 / Real.log (b : ℝ)) * Real.log ((L + 1 : ℕ) : ℝ) := by
      dsimp [A_c]; ring
    have hdiv' : (L : ℝ) ≤ (Real.log C_big + 9 * Real.log (Ks + K0 + 1) + 9 * Real.log ((L + 1 : ℕ) : ℝ)) / Real.log (b : ℝ) := by
      simpa only [Nat.cast_ofNat] using hdiv
    rw [hrhs] at hdiv'
    nlinarith [hdiv', hB_le, hlogL_nn]
  exact_mod_cast (nat_le_explicit_of_log_bound hAc_nn hBc_ge1 hlogL).trans (Nat.le_ceil _)

private lemma unique_exp_ratio_bound (p1 m1 : ℕ) (hgt : 2 ^ p1 < 3 ^ m1) (Yq1 Xq2 α1 α2 : ℤ)
    (hYq : 0 < Yq1) (hXq : 0 < Xq2) :
    ∃ L_van : ℕ, ∀ L : ℕ,
      (3 : ℤ) ^ (m1 * L) * Yq1 * α1 = (2 : ℤ) ^ (p1 * L) * Xq2 * α2 →
      ¬ (α1 = 0 ∧ α2 = 0) → L ≤ L_van := by
  by_cases h : ∃ L : ℕ, (3 : ℤ) ^ (m1 * L) * Yq1 * α1 = (2 : ℤ) ^ (p1 * L) * Xq2 * α2 ∧ ¬ (α1 = 0 ∧ α2 = 0)
  · obtain ⟨L0, hL0, hnz⟩ := h
    refine ⟨L0, fun L hL _ => ?_⟩
    have hα1_ne : α1 ≠ 0 := fun hz => by
      rw [hz, mul_zero] at hL0
      have hα2 : α2 = 0 := (mul_eq_zero.mp hL0.symm).resolve_left (by positivity)
      exact hnz ⟨hz, hα2⟩
    have hcross : (3 : ℤ) ^ (m1 * L) * (2 : ℤ) ^ (p1 * L0) =
        (3 : ℤ) ^ (m1 * L0) * (2 : ℤ) ^ (p1 * L) := by
      apply mul_left_cancel₀ (mul_ne_zero hYq.ne' hα1_ne)
      calc Yq1 * α1 * ((3 : ℤ) ^ (m1 * L) * (2 : ℤ) ^ (p1 * L0))
          = ((3 : ℤ) ^ (m1 * L) * Yq1 * α1) * (2 : ℤ) ^ (p1 * L0) := by ring
        _ = ((2 : ℤ) ^ (p1 * L0) * Xq2 * α2) * (2 : ℤ) ^ (p1 * L) := by rw [hL]; ring
        _ = Yq1 * α1 * ((3 : ℤ) ^ (m1 * L0) * (2 : ℤ) ^ (p1 * L)) := by rw [← hL0]; ring
    by_contra hgtL; push Not at hgtL
    have h1 : (2 : ℤ) ^ (p1 * L0) * (2 : ℤ) ^ (p1 * (L - L0)) = (2 : ℤ) ^ (p1 * L) := by
      rw [← pow_add]; congr 1; rw [← Nat.mul_add]; congr 1; omega
    have h2 : (3 : ℤ) ^ (m1 * L0) * (3 : ℤ) ^ (m1 * (L - L0)) = (3 : ℤ) ^ (m1 * L) := by
      rw [← pow_add]; congr 1; rw [← Nat.mul_add]; congr 1; omega
    have hmul : (3 : ℤ) ^ (m1 * L0) * (2 : ℤ) ^ (p1 * L0) * (3 : ℤ) ^ (m1 * (L - L0)) =
        (3 : ℤ) ^ (m1 * L0) * (2 : ℤ) ^ (p1 * L0) * (2 : ℤ) ^ (p1 * (L - L0)) := by
      calc _ = (3 : ℤ) ^ (m1 * L0) * (3 : ℤ) ^ (m1 * (L - L0)) * (2 : ℤ) ^ (p1 * L0) := by ring
        _ = (3 : ℤ) ^ (m1 * L) * (2 : ℤ) ^ (p1 * L0) := by rw [h2]
        _ = (3 : ℤ) ^ (m1 * L0) * (2 : ℤ) ^ (p1 * L) := hcross
        _ = _ := by rw [mul_assoc, h1]
    have heq := mul_left_cancel₀ (by positivity : (3 : ℤ) ^ (m1 * L0) * (2 : ℤ) ^ (p1 * L0) ≠ 0) hmul
    have hlt' : ((2 : ℤ) ^ p1) ^ (L - L0) < ((3 : ℤ) ^ m1) ^ (L - L0) :=
      pow_lt_pow_left₀ (by exact_mod_cast hgt) (by positivity) (by omega)
    rw [← pow_mul, ← pow_mul] at hlt'; omega
  · exact ⟨0, fun L hL hnz => absurd ⟨L, hL, hnz⟩ h⟩

private lemma spacer_branch_B_bound
    {c : ℤ} (hc : 1 ≤ c) {p1 m1 p2 m2 pq1 mq1 pq2 mq2 L M : ℕ}
    (hp1 : 1 ≤ p1) (hm1 : 1 ≤ m1) (hp2 : 1 ≤ p2) (hm2 : 1 ≤ m2)
    (hL : 1 ≤ L) (hM : 1 ≤ M)
    (h1 : 2 ^ p1 < 3 ^ m1) (h2 : 3 ^ m2 < 2 ^ p2)
    {E1 D2 Xq1 Yq2 C1 α1 α2 x0 : ℤ}
    (hE1 : 0 < E1) (hD2 : 0 < D2) (hC1 : 1 ≤ C1) (hx0 : 1 ≤ x0)
    (hXq1 : 0 < Xq1) (hYq2 : 0 < Yq2)
    {C₉ : ℝ} (hC9_pos : 0 < C₉)
    (hmeas : ∀ (s a : ℕ), 1 ≤ s → a ≤ s →
      1 ≤ |(s : ℝ) * Real.log 2 - (a : ℝ) * Real.log 3| * (C₉ * (s : ℝ) ^ (9 : ℝ)))
    (hD_eq_neg : (2 : ℤ) ^ (p1 * L + pq1 + p2 * M + pq2) < (3 : ℤ) ^ (m1 * L + mq1 + m2 * M + mq2))
    (heq1 : ((2 : ℤ) ^ (p1 * L + pq1 + p2 * M + pq2) - (3 : ℤ) ^ (m1 * L + mq1 + m2 * M + mq2)) *
        D2 * (E1 * x0 + c * C1) =
      c * (2 : ℤ) ^ (p1 * L) * ((2 : ℤ) ^ (p2 * M) * Xq1 * α1 - (3 : ℤ) ^ (m2 * M) * Yq2 * α2)) :
    let B_coef : ℝ := (Xq1 : ℝ) * (|α1| : ℝ) + (Yq2 : ℝ) * (|α2| : ℝ)
    let C_big2 : ℝ := max 1 ((c : ℝ) * (B_coef + 1) * max 2 (2 * C₉))
    let K21 : ℝ := ((m1 : ℝ) * Real.log 3) / ((p2 : ℝ) * Real.log 2 - (m2 : ℝ) * Real.log 3)
    let O21 : ℝ := (((mq1 + mq2 : ℕ) : ℝ) * Real.log 3) / ((p2 : ℝ) * Real.log 2 - (m2 : ℝ) * Real.log 3)
    let Ks2 : ℝ := max 1 ((p2 : ℝ) * K21 + (p1 : ℝ))
    let K02 : ℝ := (p2 : ℝ) * O21 + ((pq1 + pq2 : ℕ) : ℝ)
    (2 : ℝ) ^ (p1 * L) ≤ C_big2 * (Ks2 * (L : ℝ) + K02) ^ (9 : ℕ) ∧ (M : ℝ) ≤ K21 * (L : ℝ) + O21 := by
  intro B_coef C_big2 K21 O21 Ks2 K02
  set S := p1 * L + pq1 + p2 * M + pq2
  set A := m1 * L + mq1 + m2 * M + mq2
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ A
  have hS_pos' : 1 ≤ S := by have := Nat.mul_pos hp2 hM; dsimp [S]; omega
  have hA_pos : 1 ≤ A := by have := Nat.mul_pos hm1 hL; dsimp [A]; omega
  have hD_odd : D % 2 = 1 := by
    have h2e : ((2 : ℤ) ^ S) % 2 = 0 := by
      obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S ≠ 0); rw [hs, pow_succ']; omega
    have h3o : ((3 : ℤ) ^ A) % 2 = 1 := by
      induction A with | zero => norm_num | succ n ih => rw [pow_succ']; omega
    dsimp [D]; omega
  have hdvd2 : (2 : ℤ) ^ (p1 * L) ∣ (D2 * (E1 * x0 + c * C1)) :=
    (coprime_pow2_int_odd (p1 * L) hD_odd).dvd_of_dvd_mul_left
      ⟨c * ((2 : ℤ) ^ (p2 * M) * Xq1 * α1 - (3 : ℤ) ^ (m2 * M) * Yq2 * α2), by linarith [heq1]⟩
  obtain ⟨v, hv⟩ := hdvd2
  have hpos_l : 0 < D2 * (E1 * x0 + c * C1) :=
    mul_pos hD2 (add_pos (mul_pos hE1 (by omega)) (mul_pos (by omega) (by omega)))
  have hv_pos : 1 ≤ v := by
    have : 0 < v := pos_of_mul_pos_right (hv ▸ hpos_l) (by positivity)
    omega
  have hDv : (-D) * v = c * ((3 : ℤ) ^ (m2 * M) * Yq2 * α2 - (2 : ℤ) ^ (p2 * M) * Xq1 * α1) := by
    apply mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (p1 * L) ≠ 0)
    have h1' : D * (D2 * (E1 * x0 + c * C1)) =
        c * (2 : ℤ) ^ (p1 * L) * ((2 : ℤ) ^ (p2 * M) * Xq1 * α1 - (3 : ℤ) ^ (m2 * M) * Yq2 * α2) := by
      dsimp [D, S, A]; linarith [heq1]
    rw [hv] at h1'; linear_combination -h1'
  have hY2_le : (3 : ℤ) ^ (m2 * M) ≤ (2 : ℤ) ^ (p2 * M) := by
    rw [pow_mul, pow_mul]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2.le) M
  have htri : |(3 : ℤ) ^ (m2 * M) * Yq2 * α2 - (2 : ℤ) ^ (p2 * M) * Xq1 * α1| ≤
      (2 : ℤ) ^ (p2 * M) * (Xq1 * |α1| + Yq2 * |α2|) := by
    have := abs_add_le ((3 : ℤ) ^ (m2 * M) * Yq2 * α2) (-((2 : ℤ) ^ (p2 * M) * Xq1 * α1))
    rw [← sub_eq_add_neg, abs_neg, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℤ) < (3 : ℤ) ^ (m2 * M)), abs_of_pos hYq2,
        abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ (p2 * M)), abs_of_pos hXq1] at this
    have hterm1 : (3 : ℤ) ^ (m2 * M) * Yq2 * |α2| ≤ (2 : ℤ) ^ (p2 * M) * Yq2 * |α2| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hY2_le hYq2.le) (abs_nonneg _)
    linarith
  have hleZ : (3 : ℤ) ^ A - (2 : ℤ) ^ S ≤ c * (2 : ℤ) ^ (p2 * M) * (Xq1 * |α1| + Yq2 * |α2|) := by
    calc (3 : ℤ) ^ A - (2 : ℤ) ^ S = -D := by dsimp [D]; ring
      _ ≤ (-D) * v := le_mul_of_one_le_right (by dsimp [D]; linarith) hv_pos
      _ = c * ((3 : ℤ) ^ (m2 * M) * Yq2 * α2 - (2 : ℤ) ^ (p2 * M) * Xq1 * α1) := hDv
      _ ≤ c * |(3 : ℤ) ^ (m2 * M) * Yq2 * α2 - (2 : ℤ) ^ (p2 * M) * Xq1 * α1| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by omega)
      _ ≤ c * ((2 : ℤ) ^ (p2 * M) * (Xq1 * |α1| + Yq2 * |α2|)) := mul_le_mul_of_nonneg_left htri (by omega)
      _ = _ := by ring
  have hD_le_R : (3 : ℝ) ^ A - (2 : ℝ) ^ S ≤ (c : ℝ) * (B_coef + 1) * (2 : ℝ) ^ (p2 * M) := by
    have hR : (3 : ℝ) ^ A - (2 : ℝ) ^ S ≤ (c : ℝ) * (2 : ℝ) ^ (p2 * M) * B_coef := by
      have hc' := (Int.cast_le (R := ℝ)).mpr hleZ; push_cast at hc'; dsimp [B_coef]; exact hc'
    have h2M_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (p2 * M) := by positivity
    have hc_nn : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : 0 ≤ c)
    calc (3 : ℝ) ^ A - (2 : ℝ) ^ S
        ≤ (c : ℝ) * (2 : ℝ) ^ (p2 * M) * B_coef := hR
      _ ≤ (c : ℝ) * (2 : ℝ) ^ (p2 * M) * (B_coef + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc_nn h2M_nn)
      _ = (c : ℝ) * (B_coef + 1) * (2 : ℝ) ^ (p2 * M) := by ring
  have hgap := wu_kappa9_three_pow_sub_two_pow hC9_pos hmeas hS_pos' hA_pos hD_eq_neg
  have hden_pos : 0 < max 2 (2 * C₉) * (S : ℝ) ^ (9 : ℕ) := by positivity
  have h2_bd : (2 : ℝ) ^ (p1 * L) ≤ C_big2 * (S : ℝ) ^ (9 : ℕ) := by
    have h2' := mul_le_mul_of_nonneg_left (hgap.trans hD_le_R) hden_pos.le
    rw [show max 2 (2 * C₉) * (S : ℝ) ^ (9 : ℕ) *
        ((2 : ℝ) ^ S / (max 2 (2 * C₉) * (S : ℝ) ^ (9 : ℕ))) = (2 : ℝ) ^ S by field_simp [hden_pos.ne']] at h2'
    have hsplit : (2 : ℝ) ^ (p1 * L) * (2 : ℝ) ^ (p2 * M) ≤ (2 : ℝ) ^ S := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by dsimp [S]; omega)
    have hcb : (c : ℝ) * (B_coef + 1) * max 2 (2 * C₉) ≤ C_big2 := le_max_right _ _
    have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ (p2 * M) := by positivity
    have hS9_nn : (0 : ℝ) ≤ (S : ℝ) ^ (9 : ℕ) := by positivity
    have hmul : (2 : ℝ) ^ (p1 * L) * (2 : ℝ) ^ (p2 * M) ≤ C_big2 * (S : ℝ) ^ (9 : ℕ) * (2 : ℝ) ^ (p2 * M) :=
      calc (2 : ℝ) ^ (p1 * L) * (2 : ℝ) ^ (p2 * M)
          ≤ (2 : ℝ) ^ S := hsplit
        _ ≤ max 2 (2 * C₉) * (S : ℝ) ^ (9 : ℕ) * ((c : ℝ) * (B_coef + 1) * (2 : ℝ) ^ (p2 * M)) := h2'
        _ = ((c : ℝ) * (B_coef + 1) * max 2 (2 * C₉)) * (S : ℝ) ^ (9 : ℕ) * (2 : ℝ) ^ (p2 * M) := by ring
        _ ≤ C_big2 * (S : ℝ) ^ (9 : ℕ) * (2 : ℝ) ^ (p2 * M) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcb hS9_nn) h2M_pos.le
    exact le_of_mul_le_mul_right hmul h2M_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hδ2_pos : 0 < (p2 : ℝ) * Real.log 2 - (m2 : ℝ) * Real.log 3 := by
    have h := Real.log_lt_log (by positivity) (by exact_mod_cast h2 : (3 : ℝ) ^ m2 < (2 : ℝ) ^ p2)
    rw [Real.log_pow, Real.log_pow] at h; linarith
  have hM_le_L : (M : ℝ) ≤ K21 * (L : ℝ) + O21 := by
    have hl := Real.log_lt_log (by positivity) (by exact_mod_cast hD_eq_neg : (2 : ℝ) ^ S < (3 : ℝ) ^ A)
    rw [Real.log_pow, Real.log_pow] at hl; push_cast [S, A] at hl
    have h1' : (M : ℝ) * ((p2 : ℝ) * Real.log 2 - (m2 : ℝ) * Real.log 3) ≤
        (L : ℝ) * ((m1 : ℝ) * Real.log 3) + ((mq1 + mq2 : ℕ) : ℝ) * Real.log 3 := by
      have hp1_nn : (0 : ℝ) ≤ (p1 : ℝ) := Nat.cast_nonneg p1
      have hpq_nn : (0 : ℝ) ≤ (pq1 : ℝ) + (pq2 : ℝ) := by positivity
      have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      push_cast; nlinarith [hl, hlog2, hlog3, mul_nonneg (mul_nonneg hp1_nn hL_nn) hlog2.le, mul_nonneg hpq_nn hlog2.le]
    dsimp [K21, O21]; rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hδ2_pos]; exact h1'.trans_eq (by ring)
  have hS_le_L : (S : ℝ) ≤ Ks2 * (L : ℝ) + K02 := by
    dsimp [S, Ks2, K02]; push_cast
    have hm := mul_le_mul_of_nonneg_left hM_le_L (Nat.cast_nonneg (α := ℝ) p2)
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    have hK_le : (p2 : ℝ) * K21 + (p1 : ℝ) ≤ max 1 ((p2 : ℝ) * K21 + (p1 : ℝ)) := le_max_right _ _
    nlinarith [hm, hK_le, hL_nn]
  exact ⟨h2_bd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg S) hS_le_L 9)
    (by linarith [le_max_left (1 : ℝ) ((c : ℝ) * (B_coef + 1) * max 2 (2 * C₉))])), hM_le_L⟩

private lemma spacer_branch_A_bound
    {c : ℤ} (hc : 1 ≤ c) {p1 m1 p2 m2 pq1 mq1 pq2 mq2 L M : ℕ}
    (hm1 : 1 ≤ m1) (hp2 : 1 ≤ p2) (hm2 : 1 ≤ m2)
    (hL : 1 ≤ L) (hM : 1 ≤ M)
    (h1 : 2 ^ p1 < 3 ^ m1) (h2 : 3 ^ m2 < 2 ^ p2)
    {E1 D2 Xq2 Yq1 Yq2 B2 α1 α2 x0 : ℤ}
    (hE1 : 0 < E1) (hXq2 : 0 < Xq2) (hYq1 : 0 < Yq1) (hYq2 : 0 < Yq2)
    (hvan : Xq2 * D2 * x0 ≠ c * B2)
    {C₉ : ℝ} (hC9_pos : 0 < C₉)
    (hmeas : ∀ (s a : ℕ), 1 ≤ s → a ≤ s →
      1 ≤ |(s : ℝ) * Real.log 2 - (a : ℝ) * Real.log 3| * (C₉ * (s : ℝ) ^ (9 : ℝ)))
    (hD_eq_pos : (3 : ℤ) ^ (m1 * L + mq1 + m2 * M + mq2) < (2 : ℤ) ^ (p1 * L + pq1 + p2 * M + pq2))
    (heq2 : E1 * ((2 : ℤ) ^ (p1 * L + pq1 + p2 * M + pq2) - (3 : ℤ) ^ (m1 * L + mq1 + m2 * M + mq2)) *
        (Xq2 * D2 * x0 - c * B2) =
      c * (3 : ℤ) ^ (m2 * M) * Yq2 * ((3 : ℤ) ^ (m1 * L) * Yq1 * α1 - (2 : ℤ) ^ (p1 * L) * Xq2 * α2)) :
    let A_coef : ℝ := (Yq2 : ℝ) * ((Yq1 : ℝ) * (|α1| : ℝ) + (Xq2 : ℝ) * (|α2| : ℝ))
    let C_big1 : ℝ := max 1 ((c : ℝ) * (A_coef + 1) * C₉)
    let K12 : ℝ := ((p2 : ℝ) * Real.log 2) / ((m1 : ℝ) * Real.log 3 - (p1 : ℝ) * Real.log 2)
    let O12 : ℝ := (((pq1 + pq2 : ℕ) : ℝ) * Real.log 2) / ((m1 : ℝ) * Real.log 3 - (p1 : ℝ) * Real.log 2)
    let Ks1 : ℝ := max 1 ((p1 : ℝ) * K12 + (p2 : ℝ))
    let K01 : ℝ := (p1 : ℝ) * O12 + ((pq1 + pq2 : ℕ) : ℝ)
    (3 : ℝ) ^ (m2 * M) ≤ C_big1 * (Ks1 * (M : ℝ) + K01) ^ (9 : ℕ) ∧ (L : ℝ) ≤ K12 * (M : ℝ) + O12 := by
  intro A_coef C_big1 K12 O12 Ks1 K01
  set S := p1 * L + pq1 + p2 * M + pq2
  set A := m1 * L + mq1 + m2 * M + mq2
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ A
  have hS_pos : 1 ≤ S := by have := Nat.mul_pos hp2 hM; dsimp [S]; omega
  have hA_pos : 1 ≤ A := by have := Nat.mul_pos hm1 hL; dsimp [A]; omega
  have hD_pos : 0 < D := by dsimp [D]; linarith
  have hdvd3 : (3 : ℤ) ^ (m2 * M) ∣ (E1 * (Xq2 * D2 * x0 - c * B2)) :=
    (coprime_pow3_two_pow_sub_three_pow_int (m2 * M) S A hA_pos).dvd_of_dvd_mul_left
      ⟨c * Yq2 * ((3 : ℤ) ^ (m1 * L) * Yq1 * α1 - (2 : ℤ) ^ (p1 * L) * Xq2 * α2), by
        dsimp [D, S, A] at heq2 ⊢; linarith [heq2]⟩
  obtain ⟨u, hu⟩ := hdvd3
  have hu_ne : u ≠ 0 := fun hz => by
    rw [hz, mul_zero] at hu; exact hvan (sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hE1.ne'))
  have hDu : D * u = c * Yq2 * ((3 : ℤ) ^ (m1 * L) * Yq1 * α1 - (2 : ℤ) ^ (p1 * L) * Xq2 * α2) := by
    apply mul_left_cancel₀ (by positivity : (3 : ℤ) ^ (m2 * M) ≠ 0)
    have h2' : E1 * D * (Xq2 * D2 * x0 - c * B2) =
        c * (3 : ℤ) ^ (m2 * M) * Yq2 * ((3 : ℤ) ^ (m1 * L) * Yq1 * α1 - (2 : ℤ) ^ (p1 * L) * Xq2 * α2) := heq2
    have hswap : E1 * D * (Xq2 * D2 * x0 - c * B2) = D * (E1 * (Xq2 * D2 * x0 - c * B2)) := by ring
    rw [hswap, hu] at h2'; linear_combination h2'
  have hX1_le : (2 : ℤ) ^ (p1 * L) ≤ (3 : ℤ) ^ (m1 * L) := by
    rw [pow_mul, pow_mul]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h1.le) L
  have htri : |(3 : ℤ) ^ (m1 * L) * Yq1 * α1 - (2 : ℤ) ^ (p1 * L) * Xq2 * α2| ≤
      (3 : ℤ) ^ (m1 * L) * (Yq1 * |α1| + Xq2 * |α2|) := by
    have := abs_add_le ((3 : ℤ) ^ (m1 * L) * Yq1 * α1) (-((2 : ℤ) ^ (p1 * L) * Xq2 * α2))
    rw [← sub_eq_add_neg, abs_neg, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℤ) < (3 : ℤ) ^ (m1 * L)), abs_of_pos hYq1,
        abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ (p1 * L)), abs_of_pos hXq2] at this
    have hterm2 : (2 : ℤ) ^ (p1 * L) * Xq2 * |α2| ≤ (3 : ℤ) ^ (m1 * L) * Xq2 * |α2| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX1_le hXq2.le) (abs_nonneg _)
    linarith
  have hleZ : (2 : ℤ) ^ S - (3 : ℤ) ^ A ≤ c * (3 : ℤ) ^ (m1 * L) * (Yq2 * (Yq1 * |α1| + Xq2 * |α2|)) := by
    calc (2 : ℤ) ^ S - (3 : ℤ) ^ A = D := rfl
      _ ≤ D * |u| := le_mul_of_one_le_right hD_pos.le (Int.one_le_abs hu_ne)
      _ = |D * u| := by rw [abs_mul, abs_of_pos hD_pos]
      _ = c * Yq2 * |(3 : ℤ) ^ (m1 * L) * Yq1 * α1 - (2 : ℤ) ^ (p1 * L) * Xq2 * α2| := by
          rw [hDu, abs_mul, abs_of_pos (mul_pos (by omega) hYq2)]
      _ ≤ c * Yq2 * ((3 : ℤ) ^ (m1 * L) * (Yq1 * |α1| + Xq2 * |α2|)) :=
          mul_le_mul_of_nonneg_left htri (mul_nonneg (by omega) hYq2.le)
      _ = _ := by ring
  have hD_le_R : (2 : ℝ) ^ S - (3 : ℝ) ^ A ≤ (c : ℝ) * (A_coef + 1) * (3 : ℝ) ^ (m1 * L) := by
    have hR : (2 : ℝ) ^ S - (3 : ℝ) ^ A ≤ (c : ℝ) * (3 : ℝ) ^ (m1 * L) * A_coef := by
      have hc' := (Int.cast_le (R := ℝ)).mpr hleZ; push_cast at hc'; dsimp [A_coef]; exact hc'
    have h3L_nn : (0 : ℝ) ≤ (3 : ℝ) ^ (m1 * L) := by positivity
    have hc_nn : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : 0 ≤ c)
    calc (2 : ℝ) ^ S - (3 : ℝ) ^ A
        ≤ (c : ℝ) * (3 : ℝ) ^ (m1 * L) * A_coef := hR
      _ ≤ (c : ℝ) * (3 : ℝ) ^ (m1 * L) * (A_coef + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc_nn h3L_nn)
      _ = (c : ℝ) * (A_coef + 1) * (3 : ℝ) ^ (m1 * L) := by ring
  have hAS : A < S := by
    have h2A : (2 : ℝ) ^ A ≤ (3 : ℝ) ^ A := pow_le_pow_left₀ (by norm_num) (by norm_num) A
    have h3S : (3 : ℝ) ^ A < (2 : ℝ) ^ S := by exact_mod_cast hD_eq_pos
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (lt_of_le_of_lt h2A h3S)
  have hgap_pos : 0 < (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 := by
    have hl := Real.log_lt_log (by positivity) (by exact_mod_cast hD_eq_pos : (3 : ℝ) ^ A < (2 : ℝ) ^ S)
    rw [Real.log_pow, Real.log_pow] at hl; linarith
  have hwu_int : (3 : ℝ) ^ A ≤ ((2 : ℝ) ^ S - (3 : ℝ) ^ A) * (C₉ * (S : ℝ) ^ (9 : ℕ)) := by
    have hm := hmeas S A hS_pos hAS.le
    rw [abs_of_pos hgap_pos, show (S : ℝ) ^ (9 : ℝ) = (S : ℝ) ^ (9 : ℕ) from by simp] at hm
    have he := Real.add_one_le_exp ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3)
    have hexp : (2 : ℝ) ^ S = (3 : ℝ) ^ A * Real.exp ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      field_simp [(by positivity : (3 : ℝ) ^ A ≠ 0)]
    have hbr : (3 : ℝ) ^ A * ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) ≤ (2 : ℝ) ^ S - (3 : ℝ) ^ A := by
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) A, hexp]
    have h1' := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ A)
    have hC9_nn : 0 ≤ C₉ * (S : ℝ) ^ (9 : ℕ) := by positivity
    nlinarith [h1', hbr, hC9_nn]
  have h3_bd : (3 : ℝ) ^ (m2 * M) ≤ C_big1 * (S : ℝ) ^ (9 : ℕ) := by
    have hsplit : (3 : ℝ) ^ (m1 * L) * (3 : ℝ) ^ (m2 * M) ≤ (3 : ℝ) ^ A := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by dsimp [A]; omega)
    have hcomb := hsplit.trans (hwu_int.trans (mul_le_mul_of_nonneg_right hD_le_R (by positivity)))
    have hcb : (c : ℝ) * (A_coef + 1) * C₉ ≤ C_big1 := le_max_right _ _
    have h3L_pos : (0 : ℝ) < (3 : ℝ) ^ (m1 * L) := by positivity
    have hS9_nn : (0 : ℝ) ≤ (S : ℝ) ^ (9 : ℕ) := by positivity
    have hmul : (3 : ℝ) ^ (m1 * L) * (3 : ℝ) ^ (m2 * M) ≤ (3 : ℝ) ^ (m1 * L) * (C_big1 * (S : ℝ) ^ (9 : ℕ)) :=
      calc (3 : ℝ) ^ (m1 * L) * (3 : ℝ) ^ (m2 * M)
          ≤ (c : ℝ) * (A_coef + 1) * (3 : ℝ) ^ (m1 * L) * (C₉ * (S : ℝ) ^ (9 : ℕ)) := hcomb
        _ = (3 : ℝ) ^ (m1 * L) * (((c : ℝ) * (A_coef + 1) * C₉) * (S : ℝ) ^ (9 : ℕ)) := by ring
        _ ≤ (3 : ℝ) ^ (m1 * L) * (C_big1 * (S : ℝ) ^ (9 : ℕ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcb hS9_nn) h3L_pos.le
    exact le_of_mul_le_mul_left hmul h3L_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hδ1_pos : 0 < (m1 : ℝ) * Real.log 3 - (p1 : ℝ) * Real.log 2 := by
    have h := Real.log_lt_log (by positivity) (by exact_mod_cast h1 : (2 : ℝ) ^ p1 < (3 : ℝ) ^ m1)
    rw [Real.log_pow, Real.log_pow] at h; linarith
  have hL_le_M : (L : ℝ) ≤ K12 * (M : ℝ) + O12 := by
    have hl := Real.log_lt_log (by positivity) (by exact_mod_cast hD_eq_pos : (3 : ℝ) ^ A < (2 : ℝ) ^ S)
    rw [Real.log_pow, Real.log_pow] at hl; push_cast [S, A] at hl
    have h1' : (L : ℝ) * ((m1 : ℝ) * Real.log 3 - (p1 : ℝ) * Real.log 2) ≤
        (M : ℝ) * ((p2 : ℝ) * Real.log 2) + ((pq1 + pq2 : ℕ) : ℝ) * Real.log 2 := by
      have hm2_nn : (0 : ℝ) ≤ (m2 : ℝ) := Nat.cast_nonneg m2
      have hmq_nn : (0 : ℝ) ≤ (mq1 : ℝ) + (mq2 : ℝ) := by positivity
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      push_cast; nlinarith [hl, hlog2, hlog3, mul_nonneg (mul_nonneg hm2_nn hM_nn) hlog3.le, mul_nonneg hmq_nn hlog3.le]
    dsimp [K12, O12]; rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hδ1_pos]; exact h1'.trans_eq (by ring)
  have hS_le_M : (S : ℝ) ≤ Ks1 * (M : ℝ) + K01 := by
    dsimp [S, Ks1, K01]; push_cast
    have hm := mul_le_mul_of_nonneg_left hL_le_M (Nat.cast_nonneg (α := ℝ) p1)
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hK_le : (p1 : ℝ) * K12 + (p2 : ℝ) ≤ max 1 ((p1 : ℝ) * K12 + (p2 : ℝ)) := le_max_right _ _
    nlinarith [hm, hK_le, hM_nn]
  exact ⟨h3_bd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg S) hS_le_M 9)
    (by linarith [le_max_left (1 : ℝ) ((c : ℝ) * (A_coef + 1) * C₉)])), hL_le_M⟩

private lemma spacer_branch_V_bound
    {c : ℤ} (hc : 1 ≤ c) {p1 m1 p2 m2 pq1 mq1 pq2 L M L_van : ℕ}
    (hp2 : 1 ≤ p2) (h1 : 2 ^ p1 < 3 ^ m1) (h2 : 3 ^ m2 < 2 ^ p2)
    {E1 D2 C1 C2 K1 B2 x0 y1 y2 z1 : ℤ}
    (hE1 : 0 < E1) (hD2 : 0 < D2) (hC1_nn : 0 ≤ C1) (hC2_nn : 0 ≤ C2) (hK1_nn : 0 ≤ K1)
    (hx0 : 1 ≤ x0) (hL_le_v : L ≤ L_van)
    (hvan : (2 : ℤ) ^ pq2 * D2 * x0 = c * B2)
    (h1eq : (2 : ℤ) ^ (p1 * L) * (E1 * y1 + c * C1) = (3 : ℤ) ^ (m1 * L) * (E1 * x0 + c * C1))
    (hq1 : (2 : ℤ) ^ pq1 * y2 = (3 : ℤ) ^ mq1 * y1 + c * K1)
    (h2eq : (2 : ℤ) ^ (p2 * M) * (D2 * z1 - c * C2) = (3 : ℤ) ^ (m2 * M) * (D2 * y2 - c * C2))
    (hnd : D2 * y2 ≠ c * C2) :
    let X_van : ℤ := c * |B2|
    let Y1_van : ℤ := (3 : ℤ) ^ (m1 * L_van) * (E1 * X_van + c * C1)
    let Y2_van : ℤ := (3 : ℤ) ^ mq1 * Y1_van + c * K1
    x0 ≤ X_van ∧ M ≤ (D2 * Y2_van + c * C2).toNat := by
  intro X_van Y1_van Y2_van
  have hx_le_v : x0 ≤ X_van :=
    (le_mul_of_one_le_left (by omega)
      (by
        have h2p : (1 : ℤ) ≤ (2 : ℤ) ^ pq2 := one_le_pow₀ (by norm_num)
        nlinarith [h2p, hD2] : 1 ≤ (2 : ℤ) ^ pq2 * D2)).trans
      (by rw [hvan]; exact mul_le_mul_of_nonneg_left (le_abs_self B2) (by omega))
  have hX1_le_Y1 : (2 : ℤ) ^ (p1 * L) ≤ (3 : ℤ) ^ (m1 * L) := by
    rw [pow_mul, pow_mul]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h1.le) L
  have hy1_nn : 0 ≤ y1 := by
    have hpos_rhs : 0 ≤ (3 : ℤ) ^ (m1 * L) * (E1 * x0 + c * C1) - c * (2 : ℤ) ^ (p1 * L) * C1 := by
      have h1' : c * (2 : ℤ) ^ (p1 * L) * C1 ≤ c * (3 : ℤ) ^ (m1 * L) * C1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX1_le_Y1 (by omega)) hC1_nn
      have h2' : 0 ≤ (3 : ℤ) ^ (m1 * L) * (E1 * x0) := mul_nonneg (by positivity) (mul_nonneg hE1.le (by omega))
      calc 0 ≤ (3 : ℤ) ^ (m1 * L) * (E1 * x0) := h2'
        _ ≤ (3 : ℤ) ^ (m1 * L) * (E1 * x0) + (c * (3 : ℤ) ^ (m1 * L) * C1 - c * (2 : ℤ) ^ (p1 * L) * C1) := by linarith
        _ = (3 : ℤ) ^ (m1 * L) * (E1 * x0 + c * C1) - c * (2 : ℤ) ^ (p1 * L) * C1 := by ring
    have hmul_nn : 0 ≤ E1 * (2 : ℤ) ^ (p1 * L) * y1 := by
      have he : E1 * (2 : ℤ) ^ (p1 * L) * y1 = (3 : ℤ) ^ (m1 * L) * (E1 * x0 + c * C1) - c * (2 : ℤ) ^ (p1 * L) * C1 := by
        linear_combination h1eq
      rw [he]; exact hpos_rhs
    exact nonneg_of_mul_nonneg_right hmul_nn (mul_pos hE1 (by positivity))
  have hy1_le : y1 ≤ Y1_van := by
    have h1m : E1 * y1 + c * C1 ≤ (3 : ℤ) ^ (m1 * L) * (E1 * x0 + c * C1) :=
      (le_mul_of_one_le_left (add_nonneg (mul_nonneg hE1.le hy1_nn) (mul_nonneg (by omega) hC1_nn))
        (one_le_pow₀ (by norm_num) : (1 : ℤ) ≤ (2 : ℤ) ^ (p1 * L))).trans (by linarith [h1eq])
    have hY1_le : (3 : ℤ) ^ (m1 * L) ≤ (3 : ℤ) ^ (m1 * L_van) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left m1 hL_le_v)
    have hE1y : E1 * y1 ≤ Y1_van := by
      dsimp [Y1_van]
      have hprod : (3 : ℤ) ^ (m1 * L) * (E1 * x0 + c * C1) ≤ (3 : ℤ) ^ (m1 * L_van) * (E1 * X_van + c * C1) :=
        mul_le_mul hY1_le (by nlinarith [hE1, hx_le_v])
          (add_nonneg (mul_nonneg hE1.le (by omega)) (mul_nonneg (by omega) hC1_nn)) (by positivity)
      nlinarith [h1m, hprod, hc, hC1_nn]
    exact (le_mul_of_one_le_left hy1_nn (by omega : 1 ≤ E1)).trans hE1y
  have hy2_nn : 0 ≤ y2 :=
    nonneg_of_mul_nonneg_right
      (by rw [hq1]; exact add_nonneg (mul_nonneg (by positivity) hy1_nn) (mul_nonneg (by omega) hK1_nn) :
        0 ≤ (2 : ℤ) ^ pq1 * y2) (by positivity)
  have hy2_le : y2 ≤ Y2_van :=
    (le_mul_of_one_le_left hy2_nn (one_le_pow₀ (by norm_num) : (1 : ℤ) ≤ (2 : ℤ) ^ pq1)).trans
      (by rw [hq1]; dsimp [Y2_van]; nlinarith [hy1_le, (one_le_pow₀ (by norm_num) : (1 : ℤ) ≤ (3 : ℤ) ^ mq1)])
  have h3odd : ((3 : ℤ) ^ (m2 * M)) % 2 = 1 := by
    induction (m2 * M) with | zero => norm_num | succ n ih => rw [pow_succ']; omega
  have hdvd2 : ((2 : ℤ) ^ (p2 * M)) ∣ (D2 * y2 - c * C2) :=
    (coprime_pow2_int_odd (p2 * M) h3odd).dvd_of_dvd_mul_left ⟨D2 * z1 - c * C2, by linarith [h2eq]⟩
  have h2_le : (2 : ℤ) ^ (p2 * M) ≤ |D2 * y2 - c * C2| :=
    Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hnd))
      (by rcases abs_cases (D2 * y2 - c * C2) with ⟨hb, _⟩ | ⟨hb, _⟩ <;> rw [hb] <;> [exact hdvd2; exact hdvd2.neg_right])
  have h2_le_M : (M : ℤ) ≤ (2 : ℤ) ^ (p2 * M) := by
    have h1' : M ≤ p2 * M := Nat.le_mul_of_pos_left M hp2
    have h2' : p2 * M < 2 ^ (p2 * M) := Nat.lt_two_pow_self
    exact_mod_cast (by omega : M ≤ 2 ^ (p2 * M))
  have htri := abs_add_le (D2 * y2) (-(c * C2))
  rw [← sub_eq_add_neg, abs_neg, abs_mul, abs_of_pos hD2, abs_of_nonneg hy2_nn,
      abs_of_nonneg (mul_nonneg (by omega) hC2_nn)] at htri
  have hM_Z : (M : ℤ) ≤ D2 * Y2_van + c * C2 := h2_le_M.trans (h2_le.trans (by nlinarith [htri, hy2_le]))
  exact ⟨hx_le_v, by omega⟩

private lemma spacer_hx0_from_eq2_aux
    {c : ℤ} (hc : 1 ≤ c) {p1 m1 p2 m2 L M L_star M_star : ℕ}
    (h2 : 3 ^ m2 < 2 ^ p2) (hLs : L ≤ L_star) (hMs : M ≤ M_star)
    {E1 D2 Xq2 Yq1 Yq2 B2 α1 α2 x0 D : ℤ}
    (hE1 : 0 < E1) (hD2 : 0 < D2) (hXq2 : 0 < Xq2) (hYq1 : 0 < Yq1) (hYq2 : 0 < Yq2)
    (hx0 : 1 ≤ x0) (hD_ne : D ≠ 0)
    (heq2 : E1 * D * (Xq2 * D2 * x0 - c * B2) =
      c * (3 : ℤ) ^ (m2 * M) * Yq2 * ((3 : ℤ) ^ (m1 * L) * Yq1 * α1 - (2 : ℤ) ^ (p1 * L) * Xq2 * α2)) :
    x0 ≤ c * (2 : ℤ) ^ (p2 * M_star) * Yq2 *
      ((3 : ℤ) ^ (m1 * L_star) * Yq1 * |α1| + (2 : ℤ) ^ (p1 * L_star) * Xq2 * |α2|) + c * |B2| := by
  have hD_abs : (1 : ℤ) ≤ |D| := Int.one_le_abs hD_ne
  have hLHS : |Xq2 * D2 * x0 - c * B2| ≤ |E1 * D * (Xq2 * D2 * x0 - c * B2)| := by
    rw [abs_mul, abs_mul, abs_of_pos hE1]
    exact le_mul_of_one_le_left (abs_nonneg _) (by nlinarith)
  have htri := abs_add_le ((3 : ℤ) ^ (m1 * L) * Yq1 * α1) (-((2 : ℤ) ^ (p1 * L) * Xq2 * α2))
  rw [← sub_eq_add_neg, abs_neg, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℤ) < (3 : ℤ) ^ (m1 * L)), abs_of_pos hYq1,
      abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ (p1 * L)), abs_of_pos hXq2] at htri
  have hY2_le : (3 : ℤ) ^ (m2 * M) ≤ (2 : ℤ) ^ (p2 * M_star) :=
    (by rw [pow_mul, pow_mul]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2.le) M :
      (3 : ℤ) ^ (m2 * M) ≤ (2 : ℤ) ^ (p2 * M)).trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left p2 hMs))
  have hY1_le : (3 : ℤ) ^ (m1 * L) ≤ (3 : ℤ) ^ (m1 * L_star) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left m1 hLs)
  have hX1_le : (2 : ℤ) ^ (p1 * L) ≤ (2 : ℤ) ^ (p1 * L_star) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left p1 hLs)
  have hcoeff_le : c * (3 : ℤ) ^ (m2 * M) * Yq2 ≤ c * (2 : ℤ) ^ (p2 * M_star) * Yq2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY2_le (by omega)) hYq2.le
  have hsum_le : (3 : ℤ) ^ (m1 * L) * Yq1 * |α1| + (2 : ℤ) ^ (p1 * L) * Xq2 * |α2| ≤
      (3 : ℤ) ^ (m1 * L_star) * Yq1 * |α1| + (2 : ℤ) ^ (p1 * L_star) * Xq2 * |α2| :=
    add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hY1_le hYq1.le) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX1_le hXq2.le) (abs_nonneg _))
  have hRHS : |c * (3 : ℤ) ^ (m2 * M) * Yq2 * ((3 : ℤ) ^ (m1 * L) * Yq1 * α1 - (2 : ℤ) ^ (p1 * L) * Xq2 * α2)| ≤
      c * (2 : ℤ) ^ (p2 * M_star) * Yq2 *
        ((3 : ℤ) ^ (m1 * L_star) * Yq1 * |α1| + (2 : ℤ) ^ (p1 * L_star) * Xq2 * |α2|) := by
    rw [abs_mul, abs_of_pos (mul_pos (mul_pos (by omega) (by positivity)) hYq2)]
    exact (mul_le_mul hcoeff_le htri (abs_nonneg _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hsum_le (by positivity))
  have hbr := hLHS.trans (heq2 ▸ hRHS)
  have htri2 := abs_add_le (Xq2 * D2 * x0 - c * B2) (c * B2)
  rw [show Xq2 * D2 * x0 - c * B2 + c * B2 = Xq2 * D2 * x0 by ring,
      abs_of_nonneg (mul_nonneg (mul_nonneg hXq2.le hD2.le) (by omega)),
      abs_mul, abs_of_pos (by omega : 0 < c)] at htri2
  exact (le_mul_of_one_le_left (by omega) (by nlinarith [hXq2, hD2] : 1 ≤ Xq2 * D2)).trans (by linarith)

private lemma nat_le_ceil_lin {x y ymax : ℕ} {K O : ℝ} (hK : 0 ≤ K) (hy : y ≤ ymax)
    (h : (x : ℝ) ≤ K * (y : ℝ) + O) : x ≤ Nat.ceil (K * (ymax : ℝ) + O) :=
  Nat.cast_le (α := ℝ).mp <|
    h.trans ((add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hy) hK) le_rfl).trans (Nat.le_ceil _))

/-! ## 3. Universal `0`-Axiom Pillai Spacer Cycle Finiteness (`W88-C3`) -/

/-- **Unconditional `0`-Axiom Pillai Spacer `(P₁^L, Q₁, P₂^M, Q₂)` Cycle Finiteness (`W88-C3`).**
Covers `D > 0`, `D < 0`, and the vanishing-bracket branch `Xq2 * D2 * x0 = c * B2`, with no
`x0 = x_min` hypothesis. -/
theorem all_spacer_twoBlock_pos_cycles_finite_unconditional
    (c : ℤ) (hc : 1 ≤ c) (P1 Q1 P2 Q2 : List Bool)
    (h1 : IsAscendingBlock P1) (h2 : IsDescendingBlock P2) :
    ∃ (L_star M_star X_star : ℕ),
      ∀ (L M : ℕ) (x0 y1 y2 z1 : ℤ),
        1 ≤ L → 1 ≤ M → 1 ≤ x0 →
        (let E1 := (3 : ℤ) ^ blockOnes P1 - (2 : ℤ) ^ P1.length
         (2 : ℤ) ^ (P1.length * L) * (E1 * y1 + c * blockCarry P1) =
           (3 : ℤ) ^ (blockOnes P1 * L) * (E1 * x0 + c * blockCarry P1)) →
        (2 : ℤ) ^ Q1.length * y2 = (3 : ℤ) ^ blockOnes Q1 * y1 + c * blockCarry Q1 →
        (let D2 := (2 : ℤ) ^ P2.length - (3 : ℤ) ^ blockOnes P2
         (2 : ℤ) ^ (P2.length * M) * (D2 * z1 - c * blockCarry P2) =
           (3 : ℤ) ^ (blockOnes P2 * M) * (D2 * y2 - c * blockCarry P2)) →
        (2 : ℤ) ^ Q2.length * x0 = (3 : ℤ) ^ blockOnes Q2 * z1 + c * blockCarry Q2 →
        (2 : ℤ) ^ P2.length * y2 ≠ (3 : ℤ) ^ blockOnes P2 * y2 + c * blockCarry P2 →
        L ≤ L_star ∧ M ≤ M_star ∧ x0 ≤ (X_star : ℤ) := by
  obtain ⟨C₉, _, hC9_pos, hmeas⟩ := linear_form_two_log_kappa9_unconditional
  set p1 := P1.length; set m1 := blockOnes P1
  set p2 := P2.length; set m2 := blockOnes P2
  set pq1 := Q1.length; set mq1 := blockOnes Q1
  set pq2 := Q2.length; set mq2 := blockOnes Q2
  set E1 : ℤ := (3 : ℤ) ^ m1 - (2 : ℤ) ^ p1
  set D2 : ℤ := (2 : ℤ) ^ p2 - (3 : ℤ) ^ m2
  set Xq1 : ℤ := (2 : ℤ) ^ pq1; set Yq1 : ℤ := (3 : ℤ) ^ mq1
  set Xq2 : ℤ := (2 : ℤ) ^ pq2; set Yq2 : ℤ := (3 : ℤ) ^ mq2
  set C1 := blockCarry P1; set C2 := blockCarry P2
  set K1 := blockCarry Q1; set K2 := blockCarry Q2
  set B2 : ℤ := D2 * K2 + Yq2 * C2
  set α1 : ℤ := C1 * D2 * Xq2 + C2 * E1 * Yq2 + D2 * E1 * K2
  set α2 : ℤ := C1 * D2 * Yq1 + C2 * E1 * Xq1 - D2 * E1 * K1
  have hm1_pos : 1 ≤ m1 := one_le_m1_of_asc h1
  have hp2_pos : 1 ≤ p2 := one_le_p2_of_desc h2
  have hE1_pos : 0 < E1 := by
    have hlt : (2 : ℤ) ^ p1 < (3 : ℤ) ^ m1 := by exact_mod_cast h1.2
    dsimp [E1]; linarith
  have hD2_pos : 0 < D2 := by
    have hlt : (3 : ℤ) ^ m2 < (2 : ℤ) ^ p2 := by exact_mod_cast h2.2
    dsimp [D2]; linarith
  have hC1_pos : 1 ≤ C1 := blockCarry_pos_of_ones_pos hm1_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hδ1_pos : 0 < (m1 : ℝ) * Real.log 3 - (p1 : ℝ) * Real.log 2 := by
    have h := Real.log_lt_log (by positivity) (by exact_mod_cast h1.2 : (2 : ℝ) ^ p1 < (3 : ℝ) ^ m1)
    rw [Real.log_pow, Real.log_pow] at h; linarith
  have hδ2_pos : 0 < (p2 : ℝ) * Real.log 2 - (m2 : ℝ) * Real.log 3 := by
    have h := Real.log_lt_log (by positivity) (by exact_mod_cast h2.2 : (3 : ℝ) ^ m2 < (2 : ℝ) ^ p2)
    rw [Real.log_pow, Real.log_pow] at h; linarith
  set A_coef : ℝ := (Yq2 : ℝ) * ((Yq1 : ℝ) * (|α1| : ℝ) + (Xq2 : ℝ) * (|α2| : ℝ))
  set B_coef : ℝ := (Xq1 : ℝ) * (|α1| : ℝ) + (Yq2 : ℝ) * (|α2| : ℝ)
  set C_big1 : ℝ := max 1 ((c : ℝ) * (A_coef + 1) * C₉)
  set C_big2 : ℝ := max 1 ((c : ℝ) * (B_coef + 1) * max 2 (2 * C₉))
  set K12 : ℝ := ((p2 : ℝ) * Real.log 2) / ((m1 : ℝ) * Real.log 3 - (p1 : ℝ) * Real.log 2)
  set O12 : ℝ := (((pq1 + pq2 : ℕ) : ℝ) * Real.log 2) / ((m1 : ℝ) * Real.log 3 - (p1 : ℝ) * Real.log 2)
  set Ks1 : ℝ := max 1 ((p1 : ℝ) * K12 + (p2 : ℝ))
  set K01 : ℝ := (p1 : ℝ) * O12 + ((pq1 + pq2 : ℕ) : ℝ)
  obtain ⟨M_A, hMA⟩ := pow_int_le_explicit_of_poly_bound (b := 3) (m := m2) (by decide) h2.1
    (le_max_left _ _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog2.le) hδ1_pos.le)) (Nat.cast_nonneg _))
    (le_max_left _ _) (Ks := Ks1) (K0 := K01) (C_big := C_big1)
  set L_A : ℕ := Nat.ceil (K12 * (M_A : ℝ) + O12)
  set K21 : ℝ := ((m1 : ℝ) * Real.log 3) / ((p2 : ℝ) * Real.log 2 - (m2 : ℝ) * Real.log 3)
  set O21 : ℝ := (((mq1 + mq2 : ℕ) : ℝ) * Real.log 3) / ((p2 : ℝ) * Real.log 2 - (m2 : ℝ) * Real.log 3)
  set Ks2 : ℝ := max 1 ((p2 : ℝ) * K21 + (p1 : ℝ))
  set K02 : ℝ := (p2 : ℝ) * O21 + ((pq1 + pq2 : ℕ) : ℝ)
  obtain ⟨L_B, hLB⟩ := pow_int_le_explicit_of_poly_bound (b := 2) (m := p1) (by decide) h1.1
    (le_max_left _ _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog3.le) hδ2_pos.le)) (Nat.cast_nonneg _))
    (le_max_left _ _) (Ks := Ks2) (K0 := K02) (C_big := C_big2)
  set M_B : ℕ := Nat.ceil (K21 * (L_B : ℝ) + O21)
  obtain ⟨L_van, hLvan⟩ := unique_exp_ratio_bound p1 m1 h1.2 Yq1 Xq2 α1 α2 (by positivity) (by positivity)
  set X_van : ℤ := c * |B2|
  set Y1_van : ℤ := (3 : ℤ) ^ (m1 * L_van) * (E1 * X_van + c * C1)
  set Y2_van : ℤ := Yq1 * Y1_van + c * K1
  set M_van : ℕ := (D2 * Y2_van + c * C2).toNat
  set L_star : ℕ := max (max L_A L_B) L_van
  set M_star : ℕ := max (max M_A M_B) M_van
  set X_nonvan : ℤ := c * (2 : ℤ) ^ (p2 * M_star) * Yq2 *
    ((3 : ℤ) ^ (m1 * L_star) * Yq1 * |α1| + (2 : ℤ) ^ (p1 * L_star) * Xq2 * |α2|) + c * |B2|
  set X_star : ℕ := (max X_nonvan X_van).toNat
  refine ⟨L_star, M_star, X_star, fun L M x0 y1 y2 z1 hL hM hx0 h1eq hq1 h2eq hq2 hnd => ?_⟩
  have hdual := pillai_spacer_dual_equations_exact c P1 Q1 P2 Q2 L M x0 y1 y2 z1 h1eq hq1 h2eq hq2
  dsimp only at hdual
  set S : ℕ := p1 * L + pq1 + p2 * M + pq2
  set A : ℕ := m1 * L + mq1 + m2 * M + mq2
  have hD_eq : (2 : ℤ) ^ S - (3 : ℤ) ^ A =
      (2 : ℤ) ^ (p1 * L) * Xq1 * (2 : ℤ) ^ (p2 * M) * Xq2 - (3 : ℤ) ^ (m1 * L) * Yq1 * (3 : ℤ) ^ (m2 * M) * Yq2 := by
    dsimp [S, A, Xq1, Yq1, Xq2, Yq2]; rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  have hS_pos : 1 ≤ S := by have := Nat.mul_pos hp2_pos hM; dsimp [S]; omega
  have hD_ne : (2 : ℤ) ^ S - (3 : ℤ) ^ A ≠ 0 := by
    have h2ev : ((2 : ℤ) ^ S) % 2 = 0 := by
      obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S ≠ 0); rw [hs, pow_succ']; omega
    have h3odd : ((3 : ℤ) ^ A) % 2 = 1 := by
      induction A with | zero => norm_num | succ n ih => rw [pow_succ']; omega
    omega
  have hdual1 : ((2 : ℤ) ^ S - (3 : ℤ) ^ A) * D2 * (E1 * x0 + c * C1) =
      c * (2 : ℤ) ^ (p1 * L) * ((2 : ℤ) ^ (p2 * M) * Xq1 * α1 - (3 : ℤ) ^ (m2 * M) * Yq2 * α2) := by
    have h := hdual.1; rw [← hD_eq] at h
    exact h.trans (by dsimp [α1, α2])
  have hdual2 : E1 * ((2 : ℤ) ^ S - (3 : ℤ) ^ A) * (Xq2 * D2 * x0 - c * B2) =
      c * (3 : ℤ) ^ (m2 * M) * Yq2 * ((3 : ℤ) ^ (m1 * L) * Yq1 * α1 - (2 : ℤ) ^ (p1 * L) * Xq2 * α2) := by
    have h := hdual.2; rw [← hD_eq] at h
    exact h.trans (by dsimp [α1, α2]; ring)
  have hx0_from_eq2 : L ≤ L_star → M ≤ M_star → x0 ≤ (X_star : ℤ) := fun hLs hMs =>
    (spacer_hx0_from_eq2_aux hc h2.2 hLs hMs hE1_pos hD2_pos (by positivity) (by positivity) (by positivity)
      hx0 hD_ne hdual2).trans
      ((le_max_left X_nonvan X_van).trans (Int.self_le_toNat _))
  by_cases hvan : Xq2 * D2 * x0 = c * B2
  · have hEq0 : (3 : ℤ) ^ (m1 * L) * Yq1 * α1 - (2 : ℤ) ^ (p1 * L) * Xq2 * α2 = 0 := by
      rw [hvan, sub_self, mul_zero] at hdual2
      exact (mul_eq_zero.mp hdual2.symm).resolve_left (by positivity)
    have hα_nz : ¬ (α1 = 0 ∧ α2 = 0) := fun ⟨hα1, hα2⟩ => by
      rw [hα1, hα2] at hdual1; simp only [mul_zero, sub_self] at hdual1
      exact mul_ne_zero (mul_ne_zero hD_ne hD2_pos.ne')
        (ne_of_gt (add_pos (mul_pos hE1_pos (by omega)) (mul_pos (by omega) (by omega)))) hdual1
    have hL_le_v : L ≤ L_van := hLvan L (sub_eq_zero.mp hEq0) hα_nz
    obtain ⟨hx_le_v, hM_le_v⟩ := spacer_branch_V_bound hc hp2_pos h1.2 h2.2
      hE1_pos hD2_pos (blockCarry_nonneg P1) (blockCarry_nonneg P2) (blockCarry_nonneg Q1)
      hx0 hL_le_v hvan h1eq hq1 h2eq (fun hz => hnd (by dsimp [D2] at hz; linarith))
    exact ⟨hL_le_v.trans (le_max_right _ _), hM_le_v.trans (le_max_right _ _),
      hx_le_v.trans ((le_max_right X_nonvan X_van).trans (Int.self_le_toNat _))⟩
  · rcases lt_or_gt_of_ne hD_ne with hD_neg | hD_pos
    · obtain ⟨h2_bd, hM_le_L⟩ := spacer_branch_B_bound
        (p1 := p1) (m1 := m1) (p2 := p2) (m2 := m2) (pq1 := pq1) (mq1 := mq1) (pq2 := pq2) (mq2 := mq2)
        hc h1.1 hm1_pos hp2_pos h2.1 hL hM h1.2 h2.2
        hE1_pos hD2_pos hC1_pos hx0 (by positivity) (by positivity) hC9_pos hmeas
        (by linarith) hdual1
      have hL_le : L ≤ L_B := hLB L hL h2_bd
      have hM_le : M ≤ M_B :=
        nat_le_ceil_lin (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog3.le) hδ2_pos.le) hL_le hM_le_L
      have hLs : L ≤ L_star := hL_le.trans ((le_max_right _ _).trans (le_max_left _ _))
      have hMs : M ≤ M_star := hM_le.trans ((le_max_right _ _).trans (le_max_left _ _))
      exact ⟨hLs, hMs, hx0_from_eq2 hLs hMs⟩
    · obtain ⟨h3_bd, hL_le_M⟩ := spacer_branch_A_bound
        (p1 := p1) (m1 := m1) (p2 := p2) (m2 := m2) (pq1 := pq1) (mq1 := mq1) (pq2 := pq2) (mq2 := mq2)
        hc hm1_pos hp2_pos h2.1 hL hM h1.2 h2.2
        hE1_pos (by positivity) (by positivity) (by positivity) hvan hC9_pos hmeas
        (by linarith) hdual2
      have hM_le : M ≤ M_A := hMA M hM (by exact h3_bd)
      have hL_le : L ≤ L_A :=
        nat_le_ceil_lin (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog2.le) hδ1_pos.le) hM_le hL_le_M
      have hLs : L ≤ L_star := hL_le.trans ((le_max_left _ _).trans (le_max_left _ _))
      have hMs : M ≤ M_star := hM_le.trans ((le_max_left _ _).trans (le_max_left _ _))
      exact ⟨hLs, hMs, hx0_from_eq2 hLs hMs⟩

end

end CollatzAnalytic.PillaiSpacerDualDivisibilityBase

/- APAF Bioinformatics | PillaiSpacerDualDivisibilityBase.lean | Approved | 2026-12-30 -/
