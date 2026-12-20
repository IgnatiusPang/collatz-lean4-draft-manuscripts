/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.FreeDepthUniqueLiftCardBase

/-!
# Unconditional Exponential Fourier Decay on Density `1 - 2^{-L/4}` of `C_L` (`#609` Base 4)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`) using strictly
calculus-free `add_pow` binomial bounds and one exact rational 200th-power inequality:
1. `choose_le_pow_div_pow`: `(Nat.choose n k : ℝ) ≤ (1 + x)^n / x^k` for all `x > 0`, `k ≤ n`.
2. **Theorem 4A (`freeExceptionalSet_card_le_two_pow_three_quarters`):**
   `(freeExceptionalSet L (L / 25)).card ≤ 2 ^ (3 * L / 4)` for all `L ≥ L₀` (via the exact
   explicit bound `C_exc * (L + 1) * 2^(7 * L / 10)`).
3. **Theorem 4B (`unconditional_exponential_decay_density_one_actual_ballot`):**
   For every `L ≥ L₀`, there exists an explicit `Finset (ZMod (2 ^ L))` of odd frequencies with
   cardinality `≥ 2 ^ (L - 1) - 2 ^ (3 * L / 4)` on which
   `‖ballotNu 0 0 L r‖ ≤ (11999 / 12000) ^ (L / 25)` (both unshifted and for every fixed odd
   shift `c * r`).
-/

namespace CollatzAnalytic.UnconditionalExponentialDensityOneDecayBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.SturmianFreeDepthDiamondSupermartingaleBase
open CollatzAnalytic.FreeDepthBridgeForcingAndWitnessBase
open CollatzAnalytic.FreeDepthUniqueLiftCardBase

/-! ## 1. Calculus-Free Binomial Bound & Exact Rational 200th-Power Inequality -/

/-- Calculus-free binomial tail bound from `add_pow`: `C(n, k) ≤ (1 + x)^n / x^k` (`x > 0`). -/
lemma choose_le_pow_div_pow {x : ℝ} (hx : 0 < x) {n k : ℕ} (hk : k ≤ n) :
    (Nat.choose n k : ℝ) ≤ (1 + x) ^ n / x ^ k := by
  have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hterm : x ^ k * (Nat.choose n k : ℝ) ≤ (1 + x) ^ n := by
    calc x ^ k * (Nat.choose n k : ℝ)
        = x ^ k * (1 : ℝ) ^ (n - k) * (Nat.choose n k : ℝ) := by simp
      _ ≤ ∑ m ∈ Finset.range (n + 1), x ^ m * (1 : ℝ) ^ (n - m) * (Nat.choose n m : ℝ) :=
          Finset.single_le_sum
            (f := fun m => x ^ m * (1 : ℝ) ^ (n - m) * (Nat.choose n m : ℝ))
            (fun m _ => by positivity) hmem
      _ = (x + 1) ^ n := (add_pow x 1 n).symm
      _ = (1 + x) ^ n := by ring
  rw [le_div_iff₀ (pow_pos hx k)]
  linarith

/-- Exact rational 200th-power inequality certifying exponent `< 7 / 10`. -/
lemma rational_200th_power_lt_two_pow_140 :
    (9 / 8 : ℝ) ^ 75 * (8 : ℝ) ^ 8 * (2 : ℝ) ^ 48 * (25 / 24 : ℝ) ^ 208 * (24 : ℝ) ^ 8 <
      (2 : ℝ) ^ 140 := by
  norm_num

/-- Base constant of the explicit exponential exceptional-set bound. -/
def cExcBase : ℝ := (2 : ℝ) ^ 10 * (9 / 8 : ℝ) * (25 / 24 : ℝ) ^ 2 * 24

/-- Single-term `j ≤ L / 25` upper bound via `choose_le_pow_div_pow` at `x₁ = 1/8, x₂ = 1/24`. -/
private lemma term_le_two_pow_seven_tenths {L j : ℕ} (hL : 25 ≤ L) (hj : j ≤ L / 25) :
    ((Nat.choose (freeDepthList L).length j * 2 ^ (6 * j) * Nat.choose (L + j + 1) (j + 1) : ℕ) : ℝ) ≤
      (9 / 8 : ℝ) * (25 / 24 : ℝ) ^ 2 * 24 *
        ((2 : ℝ) ^ (7 * L / 10 + 1)) := by
  set M := (freeDepthList L).length
  have hM_le : 8 * M ≤ 3 * L := freeDepthList_length_mul_eight_le (by omega)
  have hK_le : 25 * j ≤ L := by omega
  have h1 : (Nat.choose M j : ℝ) ≤ (9 / 8 : ℝ) ^ M * (8 : ℝ) ^ j := by
    by_cases hjm : j ≤ M
    · have h := choose_le_pow_div_pow (x := (1 / 8 : ℝ)) (by norm_num) hjm
      have hrw : (1 + (1 / 8 : ℝ)) ^ M / (1 / 8 : ℝ) ^ j = (9 / 8 : ℝ) ^ M * (8 : ℝ) ^ j := by
        rw [show (1 : ℝ) + 1 / 8 = 9 / 8 by norm_num, one_div, inv_pow, div_inv_eq_mul]
      rwa [hrw] at h
    · push Not at hjm
      rw [Nat.choose_eq_zero_of_lt hjm]; positivity
  have h2 : (Nat.choose (L + j + 1) (j + 1) : ℝ) ≤
      (25 / 24 : ℝ) ^ (L + j + 1) * (24 : ℝ) ^ (j + 1) := by
    have h := choose_le_pow_div_pow (x := (1 / 24 : ℝ)) (by norm_num) (by omega : j + 1 ≤ L + j + 1)
    have hrw : (1 + (1 / 24 : ℝ)) ^ (L + j + 1) / (1 / 24 : ℝ) ^ (j + 1) =
        (25 / 24 : ℝ) ^ (L + j + 1) * (24 : ℝ) ^ (j + 1) := by
      rw [show (1 : ℝ) + 1 / 24 = 25 / 24 by norm_num, one_div, inv_pow, div_inv_eq_mul]
    rwa [hrw] at h
  have hpow_step :
      (9 / 8 : ℝ) ^ M * (8 : ℝ) ^ j * (2 : ℝ) ^ (6 * j) *
        (25 / 24 : ℝ) ^ (L + j) * (24 : ℝ) ^ j ≤
      (2 : ℝ) ^ (7 * L / 10 + 1) := by
    have h200 :
        ((9 / 8 : ℝ) ^ M * (8 : ℝ) ^ j * (2 : ℝ) ^ (6 * j) *
          (25 / 24 : ℝ) ^ (L + j) * (24 : ℝ) ^ j) ^ 200 ≤
        ((2 : ℝ) ^ (7 * L / 10 + 1)) ^ 200 := by
      have hm_e : 200 * M ≤ 75 * L := by omega
      have hj_e : 200 * j ≤ 8 * L := by omega
      have hlj_e : 200 * (L + j) ≤ 208 * L := by omega
      have hl_e : 140 * L ≤ 200 * (7 * L / 10 + 1) := by omega
      have ha1 : (9 / 8 : ℝ) ^ (200 * M) ≤ ((9 / 8 : ℝ) ^ 75) ^ L := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) hm_e
      have ha2 : (8 : ℝ) ^ (200 * j) ≤ ((8 : ℝ) ^ 8) ^ L := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) hj_e
      have ha3 : (2 : ℝ) ^ (200 * (6 * j)) ≤ ((2 : ℝ) ^ 48) ^ L := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have ha4 : (25 / 24 : ℝ) ^ (200 * (L + j)) ≤ ((25 / 24 : ℝ) ^ 208) ^ L := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) hlj_e
      have ha5 : (24 : ℝ) ^ (200 * j) ≤ ((24 : ℝ) ^ 8) ^ L := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) hj_e
      have hlhs_eq :
          ((9 / 8 : ℝ) ^ M * (8 : ℝ) ^ j * (2 : ℝ) ^ (6 * j) *
            (25 / 24 : ℝ) ^ (L + j) * (24 : ℝ) ^ j) ^ 200 =
          (9 / 8 : ℝ) ^ (200 * M) * (8 : ℝ) ^ (200 * j) * (2 : ℝ) ^ (200 * (6 * j)) *
            (25 / 24 : ℝ) ^ (200 * (L + j)) * (24 : ℝ) ^ (200 * j) := by
        simp only [mul_pow, ← pow_mul, mul_comm _ 200]
      have hprod_le :
          (9 / 8 : ℝ) ^ (200 * M) * (8 : ℝ) ^ (200 * j) * (2 : ℝ) ^ (200 * (6 * j)) *
            (25 / 24 : ℝ) ^ (200 * (L + j)) * (24 : ℝ) ^ (200 * j) ≤
          ((9 / 8 : ℝ) ^ 75 * (8 : ℝ) ^ 8 * (2 : ℝ) ^ 48 *
            (25 / 24 : ℝ) ^ 208 * (24 : ℝ) ^ 8) ^ L := by
        simp only [mul_pow]
        gcongr
      have hbase_le :
          ((9 / 8 : ℝ) ^ 75 * (8 : ℝ) ^ 8 * (2 : ℝ) ^ 48 *
            (25 / 24 : ℝ) ^ 208 * (24 : ℝ) ^ 8) ^ L ≤ (2 : ℝ) ^ (140 * L) := by
        rw [show (140 * L : ℕ) = 140 * L by rfl, pow_mul]
        exact pow_le_pow_left₀ (by positivity) rational_200th_power_lt_two_pow_140.le L
      have hrhs_le : (2 : ℝ) ^ (140 * L) ≤ ((2 : ℝ) ^ (7 * L / 10 + 1)) ^ 200 := by
        rw [← pow_mul, mul_comm _ 200]
        exact pow_le_pow_right₀ (by norm_num) hl_e
      rw [hlhs_eq]
      exact (hprod_le.trans hbase_le).trans hrhs_le
    have hnn2 : 0 ≤ (2 : ℝ) ^ (7 * L / 10 + 1) := by positivity
    exact le_of_pow_le_pow_left₀ (by decide : (200 : ℕ) ≠ 0) hnn2 h200
  have hL_pow : (25 / 24 : ℝ) ^ (L + j + 1) * (24 : ℝ) ^ (j + 1) =
      (25 / 24 : ℝ) * 24 * ((25 / 24 : ℝ) ^ (L + j) * (24 : ℝ) ^ j) := by
    rw [pow_succ, pow_succ]; ring
  push_cast
  calc (Nat.choose M j : ℝ) * (2 : ℝ) ^ (6 * j) * (Nat.choose (L + j + 1) (j + 1) : ℝ)
      ≤ ((9 / 8 : ℝ) ^ M * (8 : ℝ) ^ j) * (2 : ℝ) ^ (6 * j) *
          ((25 / 24 : ℝ) ^ (L + j + 1) * (24 : ℝ) ^ (j + 1)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2 (by positivity) (by positivity)
    _ = (25 / 24 : ℝ) * 24 *
          ((9 / 8 : ℝ) ^ M * (8 : ℝ) ^ j * (2 : ℝ) ^ (6 * j) *
            (25 / 24 : ℝ) ^ (L + j) * (24 : ℝ) ^ j) := by rw [hL_pow]; ring
    _ ≤ (9 / 8 : ℝ) * (25 / 24 : ℝ) ^ 2 * 24 * (2 : ℝ) ^ (7 * L / 10 + 1) := by
        have hfac : (25 / 24 : ℝ) * 24 ≤ (9 / 8 : ℝ) * (25 / 24 : ℝ) ^ 2 * 24 := by norm_num
        calc (25 / 24 : ℝ) * 24 * _
            ≤ (25 / 24 : ℝ) * 24 * (2 : ℝ) ^ (7 * L / 10 + 1) :=
              mul_le_mul_of_nonneg_left hpow_step (by norm_num)
          _ ≤ (9 / 8 : ℝ) * (25 / 24 : ℝ) ^ 2 * 24 * (2 : ℝ) ^ (7 * L / 10 + 1) :=
              mul_le_mul_of_nonneg_right hfac (by positivity)

/-- **Theorem 4A (`0` Axioms, Exponential Exceptional-Set Bound):**
For all `L ≥ 25`, `|E_L^{free}(⌊L / 25⌋)| ≤ cExcBase * (L + 1) * 2 ^ (7 * L / 10 + 1)`, and
eventually `|E_L^{free}(⌊L / 25⌋)| ≤ 2 ^ (3 * L / 4)`. -/
theorem freeExceptionalSet_card_le_two_pow_three_quarters :
    (∀ {L : ℕ}, 25 ≤ L →
      ((freeExceptionalSet L (L / 25)).card : ℝ) ≤
        cExcBase * ((L : ℝ) + 1) * (2 : ℝ) ^ (7 * L / 10 + 1)) ∧
    (∃ L₀ : ℕ, 25 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      (freeExceptionalSet L (L / 25)).card ≤ 2 ^ (3 * L / 4)) := by
  have hexpl : ∀ {L : ℕ}, 25 ≤ L →
      ((freeExceptionalSet L (L / 25)).card : ℝ) ≤
        cExcBase * ((L : ℝ) + 1) * (2 : ℝ) ^ (7 * L / 10 + 1) := by
    intro L hL
    have hb := bottom_up_unique_lift_card_bound (L := L) (K := L / 25) (by omega)
    have hbr : ((freeExceptionalSet L (L / 25)).card : ℝ) ≤
        (2 : ℝ) ^ 10 * ∑ j ∈ Finset.range (L / 25 + 1),
          ((Nat.choose (freeDepthList L).length j * 2 ^ (6 * j) *
            Nat.choose (L + j + 1) (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast hb
    have hsum_le : ∑ j ∈ Finset.range (L / 25 + 1),
          ((Nat.choose (freeDepthList L).length j * 2 ^ (6 * j) *
            Nat.choose (L + j + 1) (j + 1) : ℕ) : ℝ) ≤
        ((L / 25 + 1 : ℕ) : ℝ) * ((9 / 8 : ℝ) * (25 / 24 : ℝ) ^ 2 * 24 * (2 : ℝ) ^ (7 * L / 10 + 1)) := by
      calc _ ≤ ∑ _ ∈ Finset.range (L / 25 + 1),
              ((9 / 8 : ℝ) * (25 / 24 : ℝ) ^ 2 * 24 * (2 : ℝ) ^ (7 * L / 10 + 1)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjl : j ≤ L / 25 := by have := Finset.mem_range.mp hj; omega
            exact term_le_two_pow_seven_tenths hL hjl
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hk_le_L : ((L / 25 + 1 : ℕ) : ℝ) ≤ (L : ℝ) + 1 := by
      exact_mod_cast (by omega : L / 25 + 1 ≤ L + 1)
    calc ((freeExceptionalSet L (L / 25)).card : ℝ)
        ≤ (2 : ℝ) ^ 10 * (((L / 25 + 1 : ℕ) : ℝ) *
            ((9 / 8 : ℝ) * (25 / 24 : ℝ) ^ 2 * 24 * (2 : ℝ) ^ (7 * L / 10 + 1))) :=
          hbr.trans (mul_le_mul_of_nonneg_left hsum_le (by norm_num))
      _ ≤ (2 : ℝ) ^ 10 * (((L : ℝ) + 1) *
            ((9 / 8 : ℝ) * (25 / 24 : ℝ) ^ 2 * 24 * (2 : ℝ) ^ (7 * L / 10 + 1))) := by
          have hc : 0 ≤ (9 / 8 : ℝ) * (25 / 24 : ℝ) ^ 2 * 24 * (2 : ℝ) ^ (7 * L / 10 + 1) := by positivity
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk_le_L hc) (by norm_num)
      _ = cExcBase * ((L : ℝ) + 1) * (2 : ℝ) ^ (7 * L / 10 + 1) := by
          unfold cExcBase; ring
  refine ⟨hexpl, ?_⟩
  -- Compare cExcBase * (L + 1) * 2^(7*L/10 + 1) ≤ 2^(3*L/4) for large L via elementary quadratic bound
  -- 2^(L/20 - 2) ≥ (L/20 - 2)^2 / 2 dominates cExcBase * (L + 1) once L ≥ 1000!
  refine ⟨100000000, by decide, fun L hL => ?_⟩
  have hr := hexpl (by omega : 25 ≤ L)
  set m : ℕ := 3 * L / 4 - (7 * L / 10 + 1)
  have hm_ge : L / 20 - 2 ≤ m := by omega
  have h2m_lb : ((m * (m - 1) / 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
    have hnat : m * (m - 1) / 2 ≤ 2 ^ m := by
      have : ∀ n : ℕ, n * (n - 1) / 2 ≤ 2 ^ n := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
            cases n with
            | zero => simp
            | succ k =>
                have hk_lin : k + 1 ≤ 2 ^ (k + 1) := Nat.le_of_lt (Nat.lt_two_pow_self)
                have hstep : (k + 1 + 1) * (k + 1 + 1 - 1) / 2 =
                    (k + 1) * (k + 1 - 1) / 2 + (k + 1) := by
                  simp only [Nat.add_sub_cancel]
                  have h1 : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
                  rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
                rw [hstep, pow_succ']; omega
      exact this m
    exact_mod_cast hnat
  have hdom : cExcBase * ((L : ℝ) + 1) ≤ (2 : ℝ) ^ m := by
    have hL_r : (100000000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hm_r : (L : ℝ) / 20 - 3 ≤ (m : ℝ) := by
      have : L ≤ 20 * (m + 3) := by omega
      have hr' : (L : ℝ) ≤ 20 * ((m : ℝ) + 3) := by exact_mod_cast this
      linarith
    have hlin : cExcBase * ((L : ℝ) + 1) ≤ ((m * (m - 1) / 2 : ℕ) : ℝ) := by
      have hdiv : ((m : ℝ) * ((m : ℝ) - 1) - 1) / 2 ≤ ((m * (m - 1) / 2 : ℕ) : ℝ) := by
        have h1 : 2 * (m * (m - 1) / 2) + 1 ≥ m * (m - 1) := by omega
        have h2 : 2 * ((m * (m - 1) / 2 : ℕ) : ℝ) + 1 ≥ ((m : ℝ) * ((m : ℝ) - 1)) := by
          have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          rw [← hsub]; exact_mod_cast h1
        linarith
      have hbase_le : cExcBase ≤ 30000 := by unfold cExcBase; norm_num
      have hpoly : 30000 * ((L : ℝ) + 1) ≤ ((m : ℝ) * ((m : ℝ) - 1) - 1) / 2 := by
        nlinarith only [hL_r, hm_r]
      calc cExcBase * ((L : ℝ) + 1) ≤ 30000 * ((L : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hbase_le (by linarith)
        _ ≤ _ := hpoly.trans hdiv
    exact hlin.trans h2m_lb
  have hreal : ((freeExceptionalSet L (L / 25)).card : ℝ) ≤ (2 : ℝ) ^ (3 * L / 4) := by
    calc ((freeExceptionalSet L (L / 25)).card : ℝ)
        ≤ cExcBase * ((L : ℝ) + 1) * (2 : ℝ) ^ (7 * L / 10 + 1) := hr
      _ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (7 * L / 10 + 1) :=
          mul_le_mul_of_nonneg_right hdom (by positivity)
      _ = (2 : ℝ) ^ (3 * L / 4) := by
          rw [← pow_add, show m + (7 * L / 10 + 1) = 3 * L / 4 by omega]
  exact_mod_cast hreal

/-- **Theorem 4B (`0` Axioms, Exponential Decay on Full Density `1 - 2^{-L/4 + 1}` of `C_L`):**
For every `L ≥ L₀`, there exists an explicit `Finset (ZMod (2 ^ L))` of odd frequencies with
cardinality `≥ 2 ^ (L - 1) - 2 ^ (3 * L / 4)` on which
`‖ballotNu 0 0 L r‖ ≤ lambdaFree6 ^ (L / 25)` (both unshifted and for every fixed odd shift `c * r`). -/
theorem unconditional_exponential_decay_density_one_actual_ballot :
    ∃ L₀ : ℕ, 25 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      (∃ F : Finset (ZMod (2 ^ L)),
        2 ^ (L - 1) - 2 ^ (3 * L / 4) ≤ F.card ∧
        ∀ r ∈ F, Odd r.val ∧ ‖ballotNu 0 0 L r‖ ≤ lambdaFree6 ^ (L / 25)) ∧
      (∀ c : ℤ, Odd c →
        ∃ F : Finset (ZMod (2 ^ L)),
          2 ^ (L - 1) - 2 ^ (3 * L / 4) ≤ F.card ∧
          ∀ r ∈ F, Odd r.val ∧
            ‖ballotNu 0 0 L ((c : ZMod (2 ^ L)) * r)‖ ≤ lambdaFree6 ^ (L / 25)) := by
  obtain ⟨L₀, hL₀, hexc⟩ := freeExceptionalSet_card_le_two_pow_three_quarters.2
  refine ⟨L₀, hL₀, fun L hL => ?_⟩
  set oddAll : Finset (ZMod (2 ^ L)) :=
    ((Finset.range (2 ^ L)).filter (fun r : ℕ => Odd r)).image (fun r : ℕ => (r : ZMod (2 ^ L)))
  have hodd_card : oddAll.card = 2 ^ (L - 1) := by
    have hinj : Set.InjOn (fun r : ℕ => (r : ZMod (2 ^ L)))
        (((Finset.range (2 ^ L)).filter (fun r : ℕ => Odd r)) : Set ℕ) := by
      intro a ha b hb hab
      have ha' : a < 2 ^ L := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb' : b < 2 ^ L := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have hv := congrArg ZMod.val hab
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hv
    dsimp only [oddAll]
    rw [Finset.card_image_of_injOn hinj]
    have hbij : ((Finset.range (2 ^ L)).filter (fun r : ℕ => Odd r)).card =
        (Finset.range (2 ^ (L - 1))).card := by
      refine Finset.card_bij (fun r _ => r / 2) ?_ ?_ ?_
      · intro r hr
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        rw [Finset.mem_range]
        have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := by
          conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
        omega
      · intro a ha b hb hab
        rcases (Finset.mem_filter.mp ha).2 with ⟨qa, rfl⟩
        rcases (Finset.mem_filter.mp hb).2 with ⟨qb, rfl⟩
        omega
      · intro q hq
        have hqlt := Finset.mem_range.mp hq
        have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := by
          conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
        refine ⟨2 * q + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨q, rfl⟩⟩, by omega⟩
    rw [hbij, Finset.card_range]
  set F₀ : Finset (ZMod (2 ^ L)) := oddAll \ freeExceptionalSet L (L / 25)
  have hF₀_card : 2 ^ (L - 1) - 2 ^ (3 * L / 4) ≤ F₀.card := by
    have hsub : freeExceptionalSet L (L / 25) ⊆ oddAll := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
      rcases Finset.mem_filter.mp hr with ⟨hrlt, hrodd, _⟩
      exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hrlt, hrodd⟩, rfl⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hodd_card]
    exact Nat.sub_le_sub_left (hexc L hL) _
  have hF₀_prop : ∀ r ∈ F₀, Odd r.val ∧ ‖ballotNu 0 0 L r‖ ≤ lambdaFree6 ^ (L / 25) := by
    intro r hr
    rcases Finset.mem_sdiff.mp hr with ⟨hr_odd, hr_nexc⟩
    rcases Finset.mem_image.mp hr_odd with ⟨rn, hrn, rfl⟩
    rcases Finset.mem_filter.mp hrn with ⟨hrn_lt, hrn_odd⟩
    have hrn_lt' : rn < 2 ^ L := Finset.mem_range.mp hrn_lt
    have hval : ((rn : ZMod (2 ^ L)).val) = rn := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hrn_lt']
    have hml_gt : L / 25 ≤ minLoudFree6 rn 0 0 L := by
      by_contra hlt; push Not at hlt
      exact hr_nexc (Finset.mem_image.mpr
        ⟨rn, Finset.mem_filter.mpr ⟨hrn_lt, hrn_odd, le_of_lt hlt⟩, rfl⟩)
    have hbd := norm_ballotNu_le_freeDiamondU2_le_pow_minLoudFree6 L rn
    have hlam0 : 0 ≤ lambdaFree6 := by unfold lambdaFree6; norm_num
    have hlam1 : lambdaFree6 ≤ 1 := by unfold lambdaFree6; norm_num
    exact ⟨by rwa [hval], (hbd.1.trans hbd.2).trans (pow_le_pow_of_le_one hlam0 hlam1 hml_gt)⟩
  refine ⟨⟨F₀, hF₀_card, hF₀_prop⟩, fun c hc => ?_⟩
  -- Odd c is a unit in ZMod (2^L), so left multiplication by c⁻¹ preserves cardinality and oddness!
  have hcop : IsCoprime (c : ℤ) ((2 ^ L : ℕ) : ℤ) := by
    rcases hc with ⟨k, rfl⟩
    have hc2 : IsCoprime (2 * k + 1 : ℤ) (2 : ℤ) := ⟨1, -k, by ring⟩
    exact hc2.pow_right
  have hu : IsUnit (c : ZMod (2 ^ L)) := by
    have hz : (2 : ZMod (2 ^ L)) ^ L = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ L)
    rcases hcop with ⟨u, v, huv⟩
    refine ⟨⟨(c : ZMod (2 ^ L)), (u : ZMod (2 ^ L)), ?_, ?_⟩, rfl⟩
    · have := congrArg (fun x : ℤ => (x : ZMod (2 ^ L))) huv
      push_cast at this; rw [hz, mul_zero, add_zero] at this
      rwa [mul_comm]
    · have := congrArg (fun x : ℤ => (x : ZMod (2 ^ L))) huv
      push_cast at this; rw [hz, mul_zero, add_zero] at this
      exact this
  rcases hu with ⟨cu, hcu⟩
  set Fc : Finset (ZMod (2 ^ L)) := F₀.image (fun x => (cu⁻¹ : (ZMod (2 ^ L))ˣ) * x)
  refine ⟨Fc, ?_, ?_⟩
  · have hinj : Function.Injective (fun x : ZMod (2 ^ L) => ((cu⁻¹ : (ZMod (2 ^ L))ˣ) : ZMod (2 ^ L)) * x) :=
      fun a b hab => by
        have := congrArg (fun y => (cu : ZMod (2 ^ L)) * y) hab
        simpa [← mul_assoc] using this
    rw [Finset.card_image_of_injective F₀ hinj]
    exact hF₀_card
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
    have ⟨hx_odd, hx_bd⟩ := hF₀_prop x hx
    have hmul_eq : (c : ZMod (2 ^ L)) * (((cu⁻¹ : (ZMod (2 ^ L))ˣ) : ZMod (2 ^ L)) * x) = x := by
      rw [← hcu, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    have hr_odd : Odd (((cu⁻¹ : (ZMod (2 ^ L))ˣ) : ZMod (2 ^ L)) * x).val := by
      by_contra hne
      have hev : 2 ∣ (((cu⁻¹ : (ZMod (2 ^ L))ˣ) : ZMod (2 ^ L)) * x).val := by
        rw [Nat.odd_iff] at hne; omega
      have h2x : 2 ∣ x.val := by
        have hx_mod := congrArg (ZMod.castHom (dvd_pow_self 2 (by omega : L ≠ 0)) (ZMod 2)) hmul_eq
        rw [map_mul] at hx_mod
        have h0 : ZMod.castHom (dvd_pow_self 2 (by omega : L ≠ 0)) (ZMod 2)
            (((cu⁻¹ : (ZMod (2 ^ L))ˣ) : ZMod (2 ^ L)) * x) = 0 := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (((cu⁻¹ : (ZMod (2 ^ L))ˣ) : ZMod (2 ^ L)) * x)]
          rw [map_natCast, ZMod.natCast_eq_zero_iff]; exact hev
        rw [h0, mul_zero] at hx_mod
        have hx0 : ((x.val : ℕ) : ZMod 2) = 0 := by
          conv_lhs => rw [← map_natCast (ZMod.castHom (dvd_pow_self 2 (by omega : L ≠ 0)) (ZMod 2)) x.val]
          simpa [ZMod.natCast_zmod_val] using hx_mod.symm
        exact (ZMod.natCast_eq_zero_iff x.val 2).mp hx0
      rcases hx_odd with ⟨q, hq⟩; omega
    exact ⟨hr_odd, by rwa [hmul_eq]⟩

end

end CollatzAnalytic.UnconditionalExponentialDensityOneDecayBase

/- APAF Bioinformatics | UnconditionalExponentialDensityOneDecayBase.lean | Approved | 2026-12-20 -/
