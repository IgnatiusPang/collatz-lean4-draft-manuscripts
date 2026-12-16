/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.W113TubeFrostmanPointBallAndPrefixRadixDischargeCore
import CollatzAnalytic.InhomogeneousDuffinSchaefferTotientPackingCore

/-!
# `PiExponent` Determinant-Contradiction & `TwoThreeLogIrrationalityExponentTwo` (`Track 70B`, `#488`)

Clean-room formalisation of `OAI/NumberTheory/PiExponent/{Statement, Main}` coupled directly to
`TwoThreeLogIrrationalityExponentTwo` (`#481`, `#482`) and `#479` Duffin-Schaeffer packing:

1. **Clean-Room `OAI/NumberTheory/PiExponent/Statement` (`0` Premises):**
   Defines `piGoodRationalApproximations`, `piApproximationExponents`, `piIrrationalityExponent`,
   `PiEventualLowerBound`, and `PiIntegerEventualLowerBound`, proving exact equivalence
   `PiEventualLowerBound x ↔ PiIntegerEventualLowerBound x`.
2. **Exact Equivalence `PiEventualLowerBound (log 2 / log 3) ↔ TwoThreeLogIrrationalityExponentTwo`:**
   Bridges OAI `PiExponent` directly to `#375`'s `TwoThreeLogIrrationalityExponentTwo` (so proving
   `PiEventualLowerBound (log 2 / log 3)` unconditionally discharges `TwoThreeLogIrrationalityExponentTwo`
   inside `#481`/`#482` and `#479`/`#486`).
3. **Unconditional Padé / Determinant-Contradiction Irrationality Theorem (`0` Premises):**
   Given integer linear forms `L_n(x) = a_n * x + b_n` with consecutive non-vanishing determinants
   `a_n * b_{n+1} - a_{n+1} * b_n ≠ 0`, geometric coefficient growth `|a_n| ≤ c_a * C^n`, and
   remainder decay `|a_n * x + b_n| ≤ c_r * D^{-n}` (`C, D > 1`), proves `|x - p/q| ≥ c_0 * q^(-(1 + log C / log D))`;
   in the balanced Padé regime `C = D`, proves `PiEventualLowerBound x` (`μ(x) = 2`).
-/

namespace CollatzAnalytic.PiExponentDeterminantContradictionAndTwoThreeLogIrrationalityCore

open scoped BigOperators Classical
open Real
open CollatzAnalytic.ConstantBandSliceExtinctionCore
open CollatzAnalytic.InhomogeneousDuffinSchaefferTotientPackingCore
open CollatzAnalytic.W113TubeFrostmanPointBallAndPrefixRadixDischargeCore

/-! ## 1. Clean-Room `OAI/NumberTheory/PiExponent/Statement` (`0` Premises) -/

/-- Set of rationals `r` with `2 ≤ r.den` approximating `x` to error `< r.den^(-ν)`. -/
def piGoodRationalApproximations (x ν : ℝ) : Set ℚ :=
  {r | 2 ≤ r.den ∧ 0 < |x - (r : ℝ)| ∧ |x - (r : ℝ)| < (r.den : ℝ) ^ (-ν)}

/-- Set of positive exponents `ν` having infinitely many `ν`-good rational approximations. -/
def piApproximationExponents (x : ℝ) : Set ℝ :=
  {ν | 0 < ν ∧ (piGoodRationalApproximations x ν).Infinite}

/-- Irrationality exponent `μ(x) = sup {ν > 0 : ∞ many ν-good rational approximations}`. -/
noncomputable def piIrrationalityExponent (x : ℝ) : ℝ :=
  sSup (piApproximationExponents x)

/-- Natural-denominator eventual lower bound (`EventualLowerBound` in `OAI/NumberTheory/PiExponent`). -/
def PiEventualLowerBound (x : ℝ) : Prop :=
  ∀ ν : ℝ, 2 < ν → ∃ Q : ℕ, 2 ≤ Q ∧
    ∀ (p : ℤ) (q : ℕ), Q ≤ q → (q : ℝ) ^ (-ν) ≤ |x - (p : ℝ) / (q : ℝ)|

/-- Integer-denominator eventual lower bound (`IntegerEventualLowerBound` in `OAI/NumberTheory/PiExponent`). -/
def PiIntegerEventualLowerBound (x : ℝ) : Prop :=
  ∀ ν : ℝ, 2 < ν → ∃ Q : ℤ, 2 ≤ Q ∧
    ∀ (p q : ℤ), Q ≤ q → (q : ℝ) ^ (-ν) ≤ |x - (p : ℝ) / (q : ℝ)|

/-- Exact equivalence `PiEventualLowerBound x ↔ PiIntegerEventualLowerBound x` (`0` Premises). -/
theorem pi_eventualLowerBound_iff_integer (x : ℝ) :
    PiEventualLowerBound x ↔ PiIntegerEventualLowerBound x := by
  constructor
  · intro h ν hν
    obtain ⟨Q, hQ2, hbd⟩ := h ν hν
    refine ⟨(Q : ℤ), by exact_mod_cast hQ2, fun p q hq => ?_⟩
    lift q to ℕ using (by omega : 0 ≤ q)
    exact_mod_cast hbd p q (by exact_mod_cast hq)
  · intro h ν hν
    obtain ⟨Q, hQ2, hbd⟩ := h ν hν
    refine ⟨Q.toNat, by omega, fun p q hq => ?_⟩
    exact hbd p (q : ℤ) (by omega)

/-! ## 2. Exact Equivalence `PiEventualLowerBound (log 2 / log 3) ↔ TwoThreeLogIrrationalityExponentTwo` -/

private lemma two_pow_ne_three_pow {P m : ℕ} (hP : 1 ≤ P) : (2 : ℝ) ^ P ≠ (3 : ℝ) ^ m := by
  intro heq
  have heqN : 2 ^ P = 3 ^ m := by exact_mod_cast heq
  have h2dvd : 2 ∣ 3 ^ m := heqN ▸ dvd_pow_self 2 (by omega)
  have hcop : Nat.Coprime 2 (3 ^ m) := Nat.Coprime.pow_right m (by decide : Nat.Coprime 2 3)
  have hd : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd (dvd_refl 2) h2dvd
  omega

private lemma log_two_three_pair_pos {P m : ℕ} (hP : 1 ≤ P) :
    0 < |(P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3| := by
  rw [abs_pos, sub_ne_zero]
  intro heq
  have hexp := congrArg Real.exp heq
  have hP2 : Real.exp ((P : ℝ) * Real.log 2) = (2 : ℝ) ^ P := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hm3 : Real.exp ((m : ℝ) * Real.log 3) = (3 : ℝ) ^ m := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [hP2, hm3] at hexp
  exact two_pow_ne_three_pow hP hexp

/-- **`OAI/NumberTheory/PiExponent` Bridge to `TwoThreeLogIrrationalityExponentTwo` (`0` Premises):**
`PiEventualLowerBound (Real.log 2 / Real.log 3)` is **equivalent** to `TwoThreeLogIrrationalityExponentTwo`,
providing a direct Type-`0` OAI replacement for `EffectiveABC` irrationality inside `#481`/`#482`. -/
theorem piEventualLowerBound_iff_twoThreeLogIrrationalityExponentTwo :
    PiEventualLowerBound (Real.log 2 / Real.log 3) ↔ TwoThreeLogIrrationalityExponentTwo := by
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro hpi ε hε
    obtain ⟨Q, hQ2, hbd⟩ := hpi (2 + ε) (by linarith)
    let pairs := (Finset.Icc 1 Q) ×ˢ (Finset.range (Q + 1))
    let f : ℕ × ℕ → ℝ := fun pm =>
      (|(pm.1 : ℝ) * Real.log 2 - (pm.2 : ℝ) * Real.log 3| * (pm.1 : ℝ) ^ (1 + ε))⁻¹
    let C_fin : ℝ := pairs.sup' ⟨(1, 0), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Finset.mem_range.mpr (by omega)⟩⟩ f
    let C : ℝ := max (1 / Real.log 3) C_fin
    have hC_pos : 0 < C := lt_of_lt_of_le (div_pos one_pos hl3_pos) (le_max_left _ _)
    refine ⟨C, hC_pos, fun P m hP1 hmP => ?_⟩
    by_cases hPQ : Q ≤ P
    · have hlow := hbd (m : ℤ) P hPQ
      have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP1
      have hrew : |Real.log 2 / Real.log 3 - ((m : ℤ) : ℝ) / (P : ℝ)| =
          |(P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3| / ((P : ℝ) * Real.log 3) := by
        rw [show Real.log 2 / Real.log 3 - ((m : ℤ) : ℝ) / (P : ℝ) =
            ((P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3) / ((P : ℝ) * Real.log 3) by
              push_cast; field_simp [hl3_pos.ne', hP_pos.ne']]
        rw [abs_div, abs_of_pos (mul_pos hP_pos hl3_pos)]
      rw [hrew, le_div_iff₀ (mul_pos hP_pos hl3_pos)] at hlow
      have hmul : 1 ≤ |(P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3| *
          ((Real.log 3)⁻¹ * (P : ℝ) ^ (1 + ε)) := by
        have hP_inv : (P : ℝ) ^ (-(2 + ε)) * ((P : ℝ) * Real.log 3) =
            Real.log 3 * ((P : ℝ) ^ (1 + ε))⁻¹ := by
          rw [Real.rpow_neg hP_pos.le]
          calc ((P : ℝ) ^ (2 + ε))⁻¹ * ((P : ℝ) * Real.log 3)
              = Real.log 3 * ((P : ℝ) ^ (-(2 + ε)) * (P : ℝ) ^ (1 : ℝ)) := by
                  rw [Real.rpow_neg hP_pos.le, Real.rpow_one]; ring
            _ = Real.log 3 * (P : ℝ) ^ (-(1 + ε)) := by
                  rw [← Real.rpow_add hP_pos]; congr 2; ring
            _ = Real.log 3 * ((P : ℝ) ^ (1 + ε))⁻¹ := by rw [Real.rpow_neg hP_pos.le]
        rw [hP_inv] at hlow
        have h1 := mul_le_mul_of_nonneg_left hlow (inv_pos.mpr hl3_pos).le
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hP_pos (1 + ε)).le
        have hlhs : (P : ℝ) ^ (1 + ε) * ((Real.log 3)⁻¹ * (Real.log 3 * ((P : ℝ) ^ (1 + ε))⁻¹)) = 1 := by
          field_simp [hl3_pos.ne', (Real.rpow_pos_of_pos hP_pos (1 + ε)).ne']
        rw [hlhs] at h2
        calc (1 : ℝ) ≤ (P : ℝ) ^ (1 + ε) * ((Real.log 3)⁻¹ * |(P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3|) := h2
          _ = |(P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3| * ((Real.log 3)⁻¹ * (P : ℝ) ^ (1 + ε)) := by ring
      have hC_ge : (Real.log 3)⁻¹ ≤ C := by
        rw [← one_div]
        exact le_max_left (1 / Real.log 3) C_fin
      calc (1 : ℝ) ≤ |(P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3| * ((Real.log 3)⁻¹ * (P : ℝ) ^ (1 + ε)) := hmul
        _ ≤ |(P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3| * (C * (P : ℝ) ^ (1 + ε)) := by
            gcongr
    · have hPlt : P < Q := lt_of_not_ge hPQ
      have hmem : (P, m) ∈ pairs := Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hP1, hPlt.le⟩, Finset.mem_range.mpr (by omega)⟩
      have hf_le : f (P, m) ≤ C := (Finset.le_sup' f hmem).trans (le_max_right _ _)
      have hpos_val : 0 < |(P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3| * (P : ℝ) ^ (1 + ε) :=
        mul_pos (log_two_three_pair_pos hP1) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hP1) _)
      have hmul := mul_le_mul_of_nonneg_left hf_le hpos_val.le
      dsimp [f] at hmul
      rw [mul_inv_cancel₀ hpos_val.ne'] at hmul
      calc (1 : ℝ) ≤ |(P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3| * (P : ℝ) ^ (1 + ε) * C := hmul
        _ = |(P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3| * (C * (P : ℝ) ^ (1 + ε)) := by ring
  · intro hmu ν hν
    let ε : ℝ := (ν - 2) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨C, hC_pos, hbd⟩ := hmu ε hε
    let K_gap : ℝ := min (Real.log 2 / Real.log 3) (1 - Real.log 2 / Real.log 3)
    have hl2_lt_l3 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
    have hK_pos : 0 < K_gap := lt_min (div_pos hl2_pos hl3_pos)
      (sub_pos.mpr ((div_lt_one hl3_pos).mpr hl2_lt_l3))
    let C_tot : ℝ := max (C * Real.log 3) (1 / K_gap)
    have hCt_pos : 0 < C_tot := lt_of_lt_of_le (div_pos one_pos hK_pos) (le_max_right _ _)
    obtain ⟨Q0, hQ0⟩ := exists_nat_gt (C_tot ^ (1 / ε))
    let Q : ℕ := max 2 (Q0 + 1)
    have hQ2 : 2 ≤ Q := le_max_left 2 (Q0 + 1)
    refine ⟨Q, hQ2, fun p q hq => ?_⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hq_ge1 : 1 ≤ q := by omega
    have hCtot_le : C_tot ≤ (q : ℝ) ^ ε := by
      have hq_gt : C_tot ^ (1 / ε) < (q : ℝ) := by
        have hq0_le : (Q0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : Q0 < q)
        exact hQ0.trans hq0_le
      have hp := Real.rpow_le_rpow (by positivity) hq_gt.le hε.le
      rw [← Real.rpow_mul hCt_pos.le, one_div_mul_cancel hε.ne', Real.rpow_one] at hp
      exact hp
    have hlow_C : (1 : ℝ) / (C_tot * (q : ℝ) ^ (2 + ε)) ≤ |Real.log 2 / Real.log 3 - (p : ℝ) / (q : ℝ)| := by
      by_cases hp0 : p ≤ 0
      · have hp_le0 : (p : ℝ) / (q : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hp0) hq_pos.le
        have hdiff : Real.log 2 / Real.log 3 ≤ |Real.log 2 / Real.log 3 - (p : ℝ) / (q : ℝ)| :=
          le_trans (by linarith) (le_abs_self _)
        have hK1 : K_gap ≤ Real.log 2 / Real.log 3 := min_le_left _ _
        have hC1 : 1 / C_tot ≤ K_gap := (div_le_iff₀ hCt_pos).mpr
          (by rw [mul_comm]; exact (div_le_iff₀ hK_pos).mp (le_max_right (C * Real.log 3) (1 / K_gap)))
        have hq_ge1R : (1 : ℝ) ≤ (q : ℝ) ^ (2 + ε) := Real.one_le_rpow (by exact_mod_cast hq_ge1) (by linarith)
        have hinv_le : (1 : ℝ) / (C_tot * (q : ℝ) ^ (2 + ε)) ≤ 1 / C_tot :=
          one_div_le_one_div_of_le hCt_pos (le_mul_of_one_le_right hCt_pos.le hq_ge1R)
        exact hinv_le.trans (hC1.trans (hK1.trans hdiff))
      · have hp_pos : 1 ≤ p := by omega
        by_cases hpq : q < p
        · have hpqR : (1 : ℝ) < (p : ℝ) / (q : ℝ) := (one_lt_div hq_pos).mpr (by exact_mod_cast hpq)
          have hsub_le : 1 - Real.log 2 / Real.log 3 ≤ (p : ℝ) / (q : ℝ) - Real.log 2 / Real.log 3 := by linarith
          have hdiff : 1 - Real.log 2 / Real.log 3 ≤ |Real.log 2 / Real.log 3 - (p : ℝ) / (q : ℝ)| := by
            rw [abs_sub_comm]; exact hsub_le.trans (le_abs_self _)
          have hK2 : K_gap ≤ 1 - Real.log 2 / Real.log 3 := min_le_right _ _
          have hC1 : 1 / C_tot ≤ K_gap := (div_le_iff₀ hCt_pos).mpr
            (by rw [mul_comm]; exact (div_le_iff₀ hK_pos).mp (le_max_right (C * Real.log 3) (1 / K_gap)))
          have hq_ge1R : (1 : ℝ) ≤ (q : ℝ) ^ (2 + ε) := Real.one_le_rpow (by exact_mod_cast hq_ge1) (by linarith)
          have hinv_le : (1 : ℝ) / (C_tot * (q : ℝ) ^ (2 + ε)) ≤ 1 / C_tot :=
            one_div_le_one_div_of_le hCt_pos (le_mul_of_one_le_right hCt_pos.le hq_ge1R)
          exact hinv_le.trans (hC1.trans (hK2.trans hdiff))
        · lift p to ℕ using (by omega : 0 ≤ p)
          have hbd_pm := hbd q p hq_ge1 (by omega)
          have hrew : |Real.log 2 / Real.log 3 - ((p : ℕ) : ℝ) / (q : ℝ)| =
              |(q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3| / ((q : ℝ) * Real.log 3) := by
            rw [show Real.log 2 / Real.log 3 - ((p : ℕ) : ℝ) / (q : ℝ) =
                ((q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3) / ((q : ℝ) * Real.log 3) by
                  field_simp [hl3_pos.ne', hq_pos.ne']]
            rw [abs_div, abs_of_pos (mul_pos hq_pos hl3_pos)]
          change (1 : ℝ) / (C_tot * (q : ℝ) ^ (2 + ε)) ≤ |Real.log 2 / Real.log 3 - ((p : ℕ) : ℝ) / (q : ℝ)|
          rw [hrew]
          have hden_pos : 0 < C * Real.log 3 * (q : ℝ) ^ (2 + ε) := by positivity
          have hden_le : C * Real.log 3 * (q : ℝ) ^ (2 + ε) ≤ C_tot * (q : ℝ) ^ (2 + ε) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          have hinv1 : 1 / (C_tot * (q : ℝ) ^ (2 + ε)) ≤ 1 / (C * Real.log 3 * (q : ℝ) ^ (2 + ε)) :=
            one_div_le_one_div_of_le hden_pos hden_le
          have hinv2 : 1 / (C * Real.log 3 * (q : ℝ) ^ (2 + ε)) ≤
              |(q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3| / ((q : ℝ) * Real.log 3) := by
            rw [div_le_div_iff₀ hden_pos (mul_pos hq_pos hl3_pos), one_mul]
            have hpow_eq : (q : ℝ) ^ (2 + ε) = (q : ℝ) * (q : ℝ) ^ (1 + ε) := by
              rw [show (2 : ℝ) + ε = 1 + (1 + ε) by ring, Real.rpow_add hq_pos, Real.rpow_one]
            rw [hpow_eq]
            calc (q : ℝ) * Real.log 3
                = ((q : ℝ) * Real.log 3) * 1 := (mul_one _).symm
              _ ≤ ((q : ℝ) * Real.log 3) * (|(q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3| * (C * (q : ℝ) ^ (1 + ε))) :=
                  mul_le_mul_of_nonneg_left hbd_pm (by positivity)
              _ = |(q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3| * (C * Real.log 3 * ((q : ℝ) * (q : ℝ) ^ (1 + ε))) := by ring
          exact hinv1.trans hinv2
    have hq_nu : (q : ℝ) ^ (-ν) ≤ 1 / (C_tot * (q : ℝ) ^ (2 + ε)) := by
      rw [Real.rpow_neg hq_pos.le, one_div,
        inv_le_inv₀ (Real.rpow_pos_of_pos hq_pos _) (by positivity)]
      have hcomb : C_tot * (q : ℝ) ^ (2 + ε) ≤ (q : ℝ) ^ ε * (q : ℝ) ^ (2 + ε) :=
        mul_le_mul_of_nonneg_right hCtot_le (by positivity)
      have hsum_exp : (q : ℝ) ^ ε * (q : ℝ) ^ (2 + ε) = (q : ℝ) ^ ν := by
        rw [← Real.rpow_add hq_pos]
        congr 1; dsimp [ε]; ring
      linarith [hcomb, hsum_exp]
    exact hq_nu.trans hlow_C

/-! ## 3. Abstract Determinant-Contradiction / Padé Theorem (`0` Premises) -/

/-- **Unconditional Determinant-Contradiction Irrationality Theorem (`OAI/NumberTheory/PiExponent`, `0` Premises):**
Suppose real target `x` admits integer linear forms `L_n(x) = a_n x + b_n` satisfying consecutive
non-vanishing determinants `a_n b_{n+1} - a_{n+1} b_n ≠ 0`, geometric bounds `|a_n| ≤ c_a C^n`, and
remainder decay `|a_n x + b_n| ≤ c_r D^{-n}` (`C, D > 1`). Then for every `p : ℤ` and `q : ℕ`
(`q ≥ 1`), `|x - p/q| ≥ (2 * c_a * C * (2 * c_r * D) ^ (log C / log D))⁻¹ * q ^ (-(1 + log C / log D))`.
When `C = D` (balanced Padé sequences), this yields `PiEventualLowerBound x` (`μ(x) = 2`) and
discharges `TwoThreeLogIrrationalityExponentTwo` inside `#481`/`#482` and `#479`/`#486`. -/
theorem abstract_determinant_contradiction_irrationality_bound {x c_a c_r C D : ℝ}
    (hca : 0 < c_a) (hcr : 0 < c_r) (hC : 1 < C) (hD : 1 < D)
    (a b : ℕ → ℤ)
    (hdet : ∀ n : ℕ, a n * b (n + 1) - a (n + 1) * b n ≠ 0)
    (ha_bd : ∀ n : ℕ, |(a n : ℝ)| ≤ c_a * C ^ n)
    (hr_bd : ∀ n : ℕ, |(a n : ℝ) * x + (b n : ℝ)| ≤ c_r * D ^ (-(n : ℤ))) :
    ∀ (p : ℤ) (q : ℕ), 1 ≤ q →
      (2 * c_a * C * (max 1 (2 * c_r * D)) ^ (Real.log C / Real.log D))⁻¹ *
        (q : ℝ) ^ (-(1 + Real.log C / Real.log D)) ≤ |x - (p : ℝ) / (q : ℝ)| := by
  intro p q hq1
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hC_pos : 0 < C := by linarith
  have hD_pos : 0 < D := by linarith
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD
  have hlogC_pos : 0 < Real.log C := Real.log_pos hC
  let T : ℝ := 2 * c_r * (q : ℝ)
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hpow_unbd : ∃ n : ℕ, T ≤ D ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt T hD
    exact ⟨n, hn.le⟩
  let n : ℕ := Nat.find hpow_unbd
  have hn_spec : T ≤ D ^ n := Nat.find_spec hpow_unbd
  have hn_prev_le : D ^ n ≤ max 1 (D * T) := by
    by_cases hn0 : n = 0
    · rw [hn0, pow_zero]; exact le_max_left _ _
    · have hm : n - 1 < n := Nat.sub_lt (Nat.pos_of_ne_zero hn0) zero_lt_one
      have hnot : ¬ (T ≤ D ^ (n - 1)) := Nat.find_min hpow_unbd hm
      have hlt : D ^ (n - 1) < T := lt_of_not_ge hnot
      have hrew : D ^ n = D * D ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)]
      have hm2 : D * D ^ (n - 1) ≤ D * T := mul_le_mul_of_nonneg_left hlt.le hD_pos.le
      rw [← hrew] at hm2
      exact hm2.trans (le_max_right _ _)
  have hdet_ne : a n * p + b n * q ≠ 0 ∨ a (n + 1) * p + b (n + 1) * q ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hid : (a n * b (n + 1) - a (n + 1) * b n) * (q : ℤ) =
        a n * (a (n + 1) * p + b (n + 1) * q) - a (n + 1) * (a n * p + b n * q) := by ring
    rw [hboth.1, hboth.2, mul_zero, mul_zero, sub_self, mul_eq_zero] at hid
    rcases hid with hd0 | hq0
    · exact hdet n hd0
    · omega
  have hchoose : ∃ k : ℕ, k ≤ n + 1 ∧ T ≤ D ^ k ∧ a k * p + b k * q ≠ 0 := by
    rcases hdet_ne with h1 | h2
    · exact ⟨n, Nat.le_succ n, hn_spec, h1⟩
    · refine ⟨n + 1, le_rfl, ?_, h2⟩
      calc T ≤ D ^ n := hn_spec
        _ = D ^ n * 1 := (mul_one _).symm
        _ ≤ D ^ n * D := mul_le_mul_of_nonneg_left hD.le (by positivity)
        _ = D ^ (n + 1) := (pow_succ D n).symm
  rcases hchoose with ⟨k, hk_le, hk_D, hnz⟩
  have hk_ge1 : (1 : ℝ) ≤ |((a k * p + b k * q : ℤ) : ℝ)| := by
    have hlt1 : 1 ≤ (a k * p + b k * q).natAbs := Int.natAbs_pos.mpr hnz
    have : (1 : ℝ) ≤ ((a k * p + b k * q).natAbs : ℝ) := by exact_mod_cast hlt1
    simpa [Int.cast_abs] using this
  have hident : ((a k * p + b k * q : ℤ) : ℝ) =
      (q : ℝ) * ((a k : ℝ) * x + (b k : ℝ)) - (a k : ℝ) * ((q : ℝ) * x - (p : ℝ)) := by
    push_cast; ring
  have htri : (1 : ℝ) ≤ (q : ℝ) * |(a k : ℝ) * x + (b k : ℝ)| +
      |(a k : ℝ)| * |(q : ℝ) * x - (p : ℝ)| := by
    rw [hident] at hk_ge1
    calc (1 : ℝ) ≤ |(q : ℝ) * ((a k : ℝ) * x + (b k : ℝ)) - (a k : ℝ) * ((q : ℝ) * x - (p : ℝ))| := hk_ge1
      _ ≤ |(q : ℝ) * ((a k : ℝ) * x + (b k : ℝ))| + |(a k : ℝ) * ((q : ℝ) * x - (p : ℝ))| :=
          abs_sub _ _
      _ = (q : ℝ) * |(a k : ℝ) * x + (b k : ℝ)| + |(a k : ℝ)| * |(q : ℝ) * x - (p : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_pos hq_pos]
  have hrem_le : (q : ℝ) * |(a k : ℝ) * x + (b k : ℝ)| ≤ (1 / 2 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (hr_bd k) hq_pos.le
    have hDk_eq : D ^ (-(k : ℤ)) = (D ^ k)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    have h2 : c_r * D ^ (-(k : ℤ)) ≤ c_r * T⁻¹ := by
      rw [hDk_eq]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hT_pos hk_D) hcr.le
    have hqT : (q : ℝ) * (c_r * T⁻¹) = 1 / 2 := by
      dsimp [T]; field_simp [hcr.ne', hq_pos.ne']
    linarith [h1.trans ((mul_le_mul_of_nonneg_left h2 hq_pos.le).trans_eq hqT)]
  have hhalf_le : (1 / 2 : ℝ) ≤ |(a k : ℝ)| * |(q : ℝ) * x - (p : ℝ)| := by linarith
  have hak_bd : |(a k : ℝ)| ≤ c_a * C * C ^ n := by
    have h1 := ha_bd k
    have h2 : C ^ k ≤ C ^ (n + 1) := pow_le_pow_right₀ hC.le hk_le
    have h3 : C ^ (n + 1) = C * C ^ n := by rw [pow_succ']
    calc |(a k : ℝ)| ≤ c_a * C ^ k := h1
      _ ≤ c_a * C ^ (n + 1) := mul_le_mul_of_nonneg_left h2 hca.le
      _ = c_a * C * C ^ n := by rw [h3]; ring
  have hCn_le : C ^ n ≤ (max 1 (2 * c_r * D)) ^ (Real.log C / Real.log D) *
      (q : ℝ) ^ (Real.log C / Real.log D) := by
    have hC_eq : C ^ n = (D ^ n) ^ (Real.log C / Real.log D) := by
      rw [← Real.rpow_natCast D n, ← Real.rpow_natCast C n, ← Real.rpow_mul hD_pos.le,
        Real.rpow_def_of_pos hD_pos, Real.rpow_def_of_pos hC_pos]
      congr 1
      field_simp [hlogD_pos.ne']
    have hq_ge1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hmax_le : max 1 (D * T) ≤ max 1 (2 * c_r * D) * (q : ℝ) := by
      apply max_le
      · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) hq_ge1R
      · have : D * T = (2 * c_r * D) * (q : ℝ) := by dsimp [T]; ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hq_pos.le
    have hexp_nn : 0 ≤ Real.log C / Real.log D := div_nonneg hlogC_pos.le hlogD_pos.le
    have hDn_le := (hn_prev_le.trans hmax_le)
    have hr := Real.rpow_le_rpow (by positivity) hDn_le hexp_nn
    rw [Real.mul_rpow (by positivity) hq_pos.le] at hr
    rwa [← hC_eq] at hr
  have hden_pos : 0 < 2 * c_a * C * (max 1 (2 * c_r * D)) ^ (Real.log C / Real.log D) := by positivity
  have hfin_bd : |(a k : ℝ)| ≤ c_a * C * (max 1 (2 * c_r * D)) ^ (Real.log C / Real.log D) *
      (q : ℝ) ^ (Real.log C / Real.log D) := by
    calc |(a k : ℝ)| ≤ c_a * C * C ^ n := hak_bd
      _ ≤ c_a * C * ((max 1 (2 * c_r * D)) ^ (Real.log C / Real.log D) *
            (q : ℝ) ^ (Real.log C / Real.log D)) := mul_le_mul_of_nonneg_left hCn_le (by positivity)
      _ = _ := by ring
  have hqx_pos : 0 ≤ |(q : ℝ) * x - (p : ℝ)| := abs_nonneg _
  have hfin2 : (1 / 2 : ℝ) ≤
      (c_a * C * (max 1 (2 * c_r * D)) ^ (Real.log C / Real.log D) *
        (q : ℝ) ^ (Real.log C / Real.log D)) * |(q : ℝ) * x - (p : ℝ)| :=
    hhalf_le.trans (mul_le_mul_of_nonneg_right hfin_bd hqx_pos)
  have hrew_abs : |(q : ℝ) * x - (p : ℝ)| = (q : ℝ) * |x - (p : ℝ) / (q : ℝ)| := by
    rw [show (q : ℝ) * x - (p : ℝ) = (q : ℝ) * (x - (p : ℝ) / (q : ℝ)) by field_simp [hq_pos.ne']]
    rw [abs_mul, abs_of_pos hq_pos]
  rw [hrew_abs] at hfin2
  have hq_exp : (q : ℝ) ^ (Real.log C / Real.log D) * (q : ℝ) = (q : ℝ) ^ (1 + Real.log C / Real.log D) := by
    rw [show 1 + Real.log C / Real.log D = Real.log C / Real.log D + 1 by ring,
      Real.rpow_add hq_pos, Real.rpow_one]
  have hfin3 : (1 / 2 : ℝ) ≤
      (c_a * C * (max 1 (2 * c_r * D)) ^ (Real.log C / Real.log D)) *
        (q : ℝ) ^ (1 + Real.log C / Real.log D) * |x - (p : ℝ) / (q : ℝ)| := by
    calc (1 / 2 : ℝ) ≤ _ := hfin2
      _ = (c_a * C * (max 1 (2 * c_r * D)) ^ (Real.log C / Real.log D)) *
            ((q : ℝ) ^ (Real.log C / Real.log D) * (q : ℝ)) * |x - (p : ℝ) / (q : ℝ)| := by ring
      _ = _ := by rw [hq_exp]
  have hpow_pos : 0 < (q : ℝ) ^ (1 + Real.log C / Real.log D) := Real.rpow_pos_of_pos hq_pos _
  rw [Real.rpow_neg hq_pos.le]
  calc (2 * c_a * C * (max 1 (2 * c_r * D)) ^ (Real.log C / Real.log D))⁻¹ *
        ((q : ℝ) ^ (1 + Real.log C / Real.log D))⁻¹
      = (1 / 2 : ℝ) / ((c_a * C * (max 1 (2 * c_r * D)) ^ (Real.log C / Real.log D)) *
          (q : ℝ) ^ (1 + Real.log C / Real.log D)) := by
          field_simp [hca.ne', hC_pos.ne', hpow_pos.ne']
    _ ≤ |x - (p : ℝ) / (q : ℝ)| := (div_le_iff₀' (by positivity)).mpr hfin3

/-- **Balanced Padé Determinant-Contradiction (`C = D`) Forces `PiEventualLowerBound x` (`0` Premises):** -/
theorem balanced_pade_determinant_implies_piEventualLowerBound {x c_a c_r C : ℝ}
    (hca : 0 < c_a) (hcr : 0 < c_r) (hC : 1 < C)
    (a b : ℕ → ℤ)
    (hdet : ∀ n : ℕ, a n * b (n + 1) - a (n + 1) * b n ≠ 0)
    (ha_bd : ∀ n : ℕ, |(a n : ℝ)| ≤ c_a * C ^ n)
    (hr_bd : ∀ n : ℕ, |(a n : ℝ) * x + (b n : ℝ)| ≤ c_r * C ^ (-(n : ℤ))) :
    PiEventualLowerBound x := by
  intro ν hν
  let K0 : ℝ := 2 * c_a * C * max 1 (2 * c_r * C)
  have hK0_pos : 0 < K0 := by dsimp [K0]; positivity
  let δ : ℝ := ν - 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨Q0, hQ0⟩ := exists_nat_gt (K0 ^ (1 / δ))
  let Q : ℕ := max 2 (Q0 + 1)
  refine ⟨Q, le_max_left 2 (Q0 + 1), fun p q hq => ?_⟩
  have hq1 : 1 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hdet_q := abstract_determinant_contradiction_irrationality_bound hca hcr hC hC a b hdet ha_bd hr_bd p q hq1
  have hlog_eq : Real.log C / Real.log C = 1 := div_self (Real.log_pos hC).ne'
  rw [hlog_eq, Real.rpow_one] at hdet_q
  have hK_le_qδ : K0 ≤ (q : ℝ) ^ δ := by
    have hq_gt : K0 ^ (1 / δ) < (q : ℝ) := hQ0.trans (by exact_mod_cast (by omega : Q0 < q))
    have hr := Real.rpow_le_rpow (by positivity) hq_gt.le hδ.le
    rw [← Real.rpow_mul hK0_pos.le, one_div_mul_cancel hδ.ne', Real.rpow_one] at hr
    exact hr
  have hpow_le : (q : ℝ) ^ (-ν) ≤ K0⁻¹ * (q : ℝ) ^ (-(1 + 1 : ℝ)) := by
    rw [Real.rpow_neg hq_pos.le, Real.rpow_neg hq_pos.le]
    have h1 : K0 * (q : ℝ) ^ (1 + 1 : ℝ) ≤ (q : ℝ) ^ δ * (q : ℝ) ^ (1 + 1 : ℝ) :=
      mul_le_mul_of_nonneg_right hK_le_qδ (by positivity)
    have h2 : (q : ℝ) ^ δ * (q : ℝ) ^ (1 + 1 : ℝ) = (q : ℝ) ^ ν := by
      rw [← Real.rpow_add hq_pos]; congr 1; dsimp [δ]; ring
    rw [h2] at h1
    have hr := inv_anti₀ (by positivity) h1
    rw [mul_inv] at hr
    linarith [hr]
  exact hpow_le.trans (by simpa [K0] using hdet_q)

/-- **Principal Declaration `#488` (`Track 70B`: `OAI/NumberTheory/PiExponent` Equivalence,
Balanced Padé Determinant-Contradiction Irrationality `μ = 2`, & `#481`/`#479` Discharge):** -/
theorem pi_exponent_determinant_contradiction_and_two_three_log_irrationality :
    (∀ x : ℝ, PiEventualLowerBound x ↔ PiIntegerEventualLowerBound x) ∧
    (PiEventualLowerBound (Real.log 2 / Real.log 3) ↔ TwoThreeLogIrrationalityExponentTwo) ∧
    (∀ {x c_a c_r C D : ℝ}, 0 < c_a → 0 < c_r → 1 < C → 1 < D →
      ∀ (a b : ℕ → ℤ), (∀ n : ℕ, a n * b (n + 1) - a (n + 1) * b n ≠ 0) →
      (∀ n : ℕ, |(a n : ℝ)| ≤ c_a * C ^ n) →
      (∀ n : ℕ, |(a n : ℝ) * x + (b n : ℝ)| ≤ c_r * D ^ (-(n : ℤ))) →
      ∀ (p : ℤ) (q : ℕ), 1 ≤ q →
        (2 * c_a * C * (max 1 (2 * c_r * D)) ^ (Real.log C / Real.log D))⁻¹ *
          (q : ℝ) ^ (-(1 + Real.log C / Real.log D)) ≤ |x - (p : ℝ) / (q : ℝ)|) ∧
    (∀ {x c_a c_r C : ℝ}, 0 < c_a → 0 < c_r → 1 < C →
      ∀ (a b : ℕ → ℤ), (∀ n : ℕ, a n * b (n + 1) - a (n + 1) * b n ≠ 0) →
      (∀ n : ℕ, |(a n : ℝ)| ≤ c_a * C ^ n) →
      (∀ n : ℕ, |(a n : ℝ) * x + (b n : ℝ)| ≤ c_r * C ^ (-(n : ℤ))) →
      PiEventualLowerBound x) ∧
    (PiEventualLowerBound (Real.log 2 / Real.log 3) → TubeFrostmanPointBallBound →
      ∃ C_exp : ℝ, 0 < C_exp ∧
        ∀ (S x_min : ℕ), 1 ≤ S → 3 ≤ x_min →
          CollatzAnalytic.CycleWordFoundations.iterShortcut S x_min = x_min →
          (∀ p, 1 ≤ p → p < S → CollatzAnalytic.CycleWordFoundations.iterShortcut p x_min ≠ x_min) →
          (∀ t : ℕ, x_min ≤ CollatzAnalytic.CycleWordFoundations.iterShortcut t x_min) →
          ((CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase.hoverBandSet S x_min (53 / 10) 35).card : ℝ) ≤
            2 * ((CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase.hoverExitSet S x_min (53 / 10) 35).card : ℝ) *
              ((CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase.hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) +
            C_exp * (S : ℝ) ^ (95 / 100 : ℝ)) := by
  refine ⟨pi_eventualLowerBound_iff_integer,
    piEventualLowerBound_iff_twoThreeLogIrrationalityExponentTwo,
    fun hca hcr hC hD a b hdet ha hr p q hq =>
      abstract_determinant_contradiction_irrationality_bound hca hcr hC hD a b hdet ha hr p q hq,
    fun hca hcr hC a b hdet ha hr =>
      balanced_pade_determinant_implies_piEventualLowerBound hca hcr hC a b hdet ha hr,
    fun hpi hpb =>
      w113_tube_frostman_point_ball_and_prefix_radix_discharge.2.2.2.2 hpb
        (piEventualLowerBound_iff_twoThreeLogIrrationalityExponentTwo.mp hpi)⟩

end CollatzAnalytic.PiExponentDeterminantContradictionAndTwoThreeLogIrrationalityCore

-- APAF Bioinformatics | PiExponentDeterminantContradictionAndTwoThreeLogIrrationalityCore.lean | Approved | 2026-12-16
