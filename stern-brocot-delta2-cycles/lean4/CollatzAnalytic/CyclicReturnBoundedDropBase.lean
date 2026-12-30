/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.KCircuitThreeAdicLteAndZeroSchlickeweiBase

/-!
# Cyclic-Return Backward Bounds, Bounded-Drop Linear Collapse & Balanced `k = 3` Wu (`SB #749` File 2)

Standalone pure-Mathlib, zero-axiom formalisation of `W96-B1a` (zero legacy
`#613`/`#614`/`#689` hub imports, zero direct `MeasureTheory`, zero direct `Padic`,
zero `maxHeartbeats` or `maxRecDepth` overrides, zero `sorryAx`, zero `Lean.ofReduceBool`;
strictly excludes `W96-B1b` per Pattern #9; `collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`). Reconciles `W96-CAVEAT-2`:

1. **Exact backward cyclic-return bound (`W96-B1a`(i)):**
   Pure-integer `3^{U_B(j)} (x_j + c) ≤ 2^{U_B(j) + R_B(j)} (x_0 + c)` (zero `Real.log`).
2. **Exact single-drop necessity (`W96-B1a`(ii)):**
   If `β log₂(x_0 + c) ≤ log₂(x_j + c)` (`β > 1`) and `r_i ≤ R_b` on `[j, k)`, then
   `((β - 1) / (k - j)) log₂(x_0 + c) + (α - 1) ≤ R_b`.
3. **Pure-integer bounded-drop collapse (`W96-B1a`(iii), `W96-CAVEAT-2`):**
   Using `3^7 = 2187 > 2048 = 2^{11}` whenever `r_j ≤ R_max`:
   `4 U < 7 R ≤ 7 R_max k`, `4 S < 11 R ≤ 11 R_max k`, the `7`-coeff bound
   `2^{7 u_j} ≤ (x_0 + c)^7 2^{(k - j)(7 R_max - 4)}`, and the strictly stronger
   `11`-coeff backward bound `2^{11 u_j + 4(k - 1 - j)} ≤ (x_0 + c)^7 2^{7(k - j) R_max}`.
4. **Exact `3`-adic LTE exponent slack (`W96-B1a`(iv)):**
   For even `r_j ≥ 2` with `u_j > 1 + v_3(r_j)`, `v_3(q_{j+1}) = 1 + v_3(r_j)` cuts the
   `u_{j+1}` ceiling by `(1 + v_3(r_j)) log₂ 3 ≥ 1.58495` bits.
5. **Balanced `k = 3` Wu crossover (`W96-B1a`(v), `W96-CAVEAT-2`):**
   For `bal3WuRhs S = 3 α log₂(3 S^9 / log 2 + 1) + 3 / log 2` (`HasTwoLogMeasure 9 1, c = 1`):
   `381 < bal3WuRhs 381`, `∀ S ≥ 382, bal3WuRhs S < S`, and `bal3WuRhs 500 < 399`.
-/

namespace CollatzAnalytic.CyclicReturnBoundedDropBase

noncomputable section

open scoped BigOperators
open CollatzAnalytic
open CollatzAnalytic.KCircuitThreeAdicLteAndZeroSchlickeweiBase

/-! ## 1. Suffix Sums & Exact `α = log 3 / log 2` Bounds -/

/-- Suffix sum `∑_{i ∈ [j, k)} f i`. -/
def suffixSum (f : ℕ → ℕ) (k j : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico j k, f i

/-- Balanced `k = 3`, `c = 1`, `HasTwoLogMeasure 9 1` Wu upper-bound RHS. -/
def bal3WuRhs (S : ℕ) : ℝ :=
  3 * (Real.log 3 / Real.log 2) *
      (Real.log (3 * (S : ℝ) ^ 9 / Real.log 2 + 1) / Real.log 2) +
    3 / Real.log 2

/-- Elementary rational bounds `1.58495 < log 3 / log 2 < 1.58498` via `3^12 / 2^19`. -/
lemma alpha_log2_three_bounds :
    (158495 : ℝ) / 100000 < Real.log 3 / Real.log 2 ∧
      Real.log 3 / Real.log 2 < (158498 : ℝ) / 100000 := by
  have hl2_gt : (0.69314 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_lt : Real.log 2 < (0.69315 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hl2_pos : 0 < Real.log 2 := by linarith
  have hlog_eq : Real.log ((3 : ℝ) ^ 12 / (2 : ℝ) ^ 19) = 12 * Real.log 3 - 19 * Real.log 2 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; ring
  have hrat_pos : (0 : ℝ) < (3 : ℝ) ^ 12 / (2 : ℝ) ^ 19 := by positivity
  have hlog_ub : Real.log ((3 : ℝ) ^ 12 / (2 : ℝ) ^ 19) ≤ (7153 : ℝ) / 524288 := by
    have h := Real.log_le_sub_one_of_pos hrat_pos
    have : (3 : ℝ) ^ 12 / (2 : ℝ) ^ 19 - 1 = (7153 : ℝ) / 524288 := by norm_num
    linarith
  have hlog_lb : (7153 : ℝ) / 531441 ≤ Real.log ((3 : ℝ) ^ 12 / (2 : ℝ) ^ 19) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hrat_pos)
    rw [Real.log_inv] at h
    have : ((3 : ℝ) ^ 12 / (2 : ℝ) ^ 19)⁻¹ - 1 = -(7153 : ℝ) / 531441 := by norm_num
    linarith
  constructor
  · rw [lt_div_iff₀ hl2_pos]
    nlinarith [hlog_eq, hlog_lb, hl2_lt]
  · rw [div_lt_iff₀ hl2_pos]
    nlinarith [hlog_eq, hlog_ub, hl2_gt]

/-- Elementary `log₂(5 / 4)` bounds `0.32179 < log₂(5 / 4) < 0.32207` via `5^3 / 4^3 = 2 * 125/128`. -/
private lemma cr_log2_five_fourths_bounds :
    (0.32179 : ℝ) < Real.log ((5 : ℝ) / 4) / Real.log 2 ∧
      Real.log ((5 : ℝ) / 4) / Real.log 2 < (0.32207 : ℝ) := by
  have hl2_gt : (0.69314 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_lt : Real.log 2 < (0.69315 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hl2_pos : 0 < Real.log 2 := by linarith
  have heq : 3 * Real.log ((5 : ℝ) / 4) = Real.log 2 + Real.log ((125 : ℝ) / 128) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ← Real.log_pow,
      ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hub : Real.log ((125 : ℝ) / 128) ≤ -(3 : ℝ) / 128 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 125 / 128); linarith
  have hlb : -(3 : ℝ) / 125 ≤ Real.log ((125 : ℝ) / 128) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < ((125 : ℝ) / 128)⁻¹)
    rw [Real.log_inv] at h; norm_num at h; linarith
  constructor
  · rw [lt_div_iff₀ hl2_pos]; nlinarith [heq, hlb, hl2_gt]
  · rw [div_lt_iff₀ hl2_pos]; nlinarith [heq, hub, hl2_lt]

/-! ## 2. Exact Backward Cyclic-Return Bound (`W96-B1a`(i)) -/

/-- **`W96-B1a`(i): Exact pure-integer backward cyclic-return bound (`0` `Real.log`).**
For any positive `3x + c` `k`-circuit (`x_k = x_0`, `x_j + c = 2^{u_j} q_j`,
`2^{r_j} x_{j+1} + c = 3^{u_j} q_j`), every `j ≤ k` satisfies:
`3^{U_B(j)} (x_j + c) ≤ 2^{U_B(j) + R_B(j)} (x_0 + c)`. -/
theorem cyclic_return_backward_bound
    {k : ℕ} (us rs xs qs : ℕ → ℕ) {c : ℕ}
    (hx_cyc : xs k = xs 0)
    (hq_def : ∀ j < k, xs j + c = 2 ^ us j * qs j)
    (hstep : ∀ j < k, 2 ^ rs j * xs (j + 1) + c = 3 ^ us j * qs j) :
    ∀ j ≤ k,
      3 ^ suffixSum us k j * (xs j + c) ≤
        2 ^ (suffixSum us k j + suffixSum rs k j) * (xs 0 + c) ∧
      (j < k → 1 ≤ qs j →
        2 ^ us j * 3 ^ suffixSum us k j ≤
          2 ^ (suffixSum us k j + suffixSum rs k j) * (xs 0 + c)) := by
  have hback : ∀ d : ℕ, d ≤ k →
      3 ^ suffixSum us k (k - d) * (xs (k - d) + c) ≤
        2 ^ (suffixSum us k (k - d) + suffixSum rs k (k - d)) * (xs 0 + c) := by
    intro d; induction d with
    | zero =>
        intro _; simp [suffixSum, hx_cyc]
    | succ d ih =>
        intro hd
        set i := k - (d + 1)
        have hi_lt : i < k := by omega
        have hi_succ : i + 1 = k - d := by omega
        have hih := ih (by omega)
        have hstep_ineq : 3 ^ us i * (xs i + c) ≤ 2 ^ (us i + rs i) * (xs (i + 1) + c) := by
          have h1 : 3 ^ us i * (xs i + c) = 2 ^ us i * (2 ^ rs i * xs (i + 1) + c) := by
            rw [hq_def i hi_lt, hstep i hi_lt]; ring
          have h2 : c ≤ 2 ^ rs i * c := Nat.le_mul_of_pos_left c (by positivity)
          rw [h1, pow_add, mul_assoc]
          exact Nat.mul_le_mul_left _ (by rw [mul_add]; exact Nat.add_le_add_left h2 _)
        have hsu : suffixSum us k i = us i + suffixSum us k (i + 1) := by
          unfold suffixSum
          have hmem : i ∈ Finset.Ico i k := Finset.mem_Ico.mpr ⟨le_rfl, hi_lt⟩
          rw [← Finset.add_sum_erase _ _ hmem]
          congr 1; congr 1; ext x; simp [Finset.mem_Ico]
        have hsr : suffixSum rs k i = rs i + suffixSum rs k (i + 1) := by
          unfold suffixSum
          have hmem : i ∈ Finset.Ico i k := Finset.mem_Ico.mpr ⟨le_rfl, hi_lt⟩
          rw [← Finset.add_sum_erase _ _ hmem]
          congr 1; congr 1; ext x; simp [Finset.mem_Ico]
        rw [hsu, hsr, pow_add, show us i + suffixSum us k (i + 1) + (rs i + suffixSum rs k (i + 1)) =
            (us i + rs i) + (suffixSum us k (i + 1) + suffixSum rs k (i + 1)) by omega,
          pow_add, hi_succ]
        calc 3 ^ us i * 3 ^ suffixSum us k (k - d) * (xs i + c)
            = 3 ^ suffixSum us k (k - d) * (3 ^ us i * (xs i + c)) := by ring
          _ ≤ 3 ^ suffixSum us k (k - d) * (2 ^ (us i + rs i) * (xs (k - d) + c)) := by
              rw [← hi_succ]; exact Nat.mul_le_mul_left _ hstep_ineq
          _ = 2 ^ (us i + rs i) * (3 ^ suffixSum us k (k - d) * (xs (k - d) + c)) := by ring
          _ ≤ 2 ^ (us i + rs i) *
                (2 ^ (suffixSum us k (k - d) + suffixSum rs k (k - d)) * (xs 0 + c)) :=
              Nat.mul_le_mul_left _ hih
          _ = 2 ^ (us i + rs i) * 2 ^ (suffixSum us k (k - d) + suffixSum rs k (k - d)) *
                (xs 0 + c) := by ring
  intro j hj
  have hmain := hback (k - j) (by omega)
  rw [show k - (k - j) = j by omega] at hmain
  refine ⟨hmain, fun hlt hq_pos => ?_⟩
  have h2u : 2 ^ us j ≤ xs j + c := by rw [hq_def j hlt]; exact Nat.le_mul_of_pos_right _ hq_pos
  exact (show 2 ^ us j * 3 ^ suffixSum us k j = 3 ^ suffixSum us k j * 2 ^ us j by ring) ▸
    (Nat.mul_le_mul_left _ h2u).trans hmain

/-! ## 3. Exact Single-Drop Necessity (`W96-B1a`(ii)) -/

/-- **`W96-B1a`(ii): Exact single-drop necessity theorem.**
If `β log₂(x_0 + c) ≤ log₂(x_j + c)` (`β > 1`) and every drop on `[j, k)` is at most `R_b`,
then `((β - 1) / (k - j)) log₂(x_0 + c) + (α - 1) ≤ R_b`. -/
theorem single_drop_necessity
    {k j R_b : ℕ} {us rs xs : ℕ → ℕ} {c : ℕ} {β : ℝ}
    (hj : j < k) (hβ : 1 < β) (hx0 : 1 ≤ xs 0 + c) (hxj : 1 ≤ xs j + c)
    (hu : ∀ i < k, 1 ≤ us i) (hr : ∀ i ∈ Finset.Ico j k, rs i ≤ R_b)
    (hback : 3 ^ suffixSum us k j * (xs j + c) ≤
      2 ^ (suffixSum us k j + suffixSum rs k j) * (xs 0 + c))
    (hpeak : β * (Real.log (xs 0 + c : ℝ) / Real.log 2) ≤
      Real.log (xs j + c : ℝ) / Real.log 2) :
    let α : ℝ := Real.log 3 / Real.log 2
    ((β - 1) / ((k - j : ℕ) : ℝ)) * (Real.log (xs 0 + c : ℝ) / Real.log 2) + (α - 1) ≤
      (R_b : ℝ) := by
  intro α
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα_gt1 : 1 < α := (one_lt_div hl2).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  have hUb_ge : k - j ≤ suffixSum us k j := by
    have := Finset.sum_le_sum fun i (hi : i ∈ Finset.Ico j k) => hu i (Finset.mem_Ico.mp hi).2
    simpa [suffixSum, Finset.sum_const, Nat.card_Ico] using this
  have hRb_le : suffixSum rs k j ≤ (k - j) * R_b := by
    have := Finset.sum_le_sum hr
    simpa [suffixSum, Finset.sum_const, Nat.card_Ico, smul_eq_mul] using this
  have hlog_ineq : Real.log ((3 : ℝ) ^ suffixSum us k j * (xs j + c : ℝ)) ≤
      Real.log ((2 : ℝ) ^ (suffixSum us k j + suffixSum rs k j) * (xs 0 + c : ℝ)) :=
    Real.log_le_log (mul_pos (by positivity) (by
      have h : (1 : ℝ) ≤ ((xs j + c : ℕ) : ℝ) := by exact_mod_cast hxj
      push_cast at h; linarith)) (by exact_mod_cast hback)
  rw [Real.log_mul (by positivity) (by exact_mod_cast (by omega : xs j + c ≠ 0)),
    Real.log_mul (by positivity) (by exact_mod_cast (by omega : xs 0 + c ≠ 0)),
    Real.log_pow, Real.log_pow] at hlog_ineq
  have hdiv : (suffixSum us k j : ℝ) * α + Real.log (xs j + c : ℝ) / Real.log 2 ≤
      (suffixSum us k j : ℝ) + (suffixSum rs k j : ℝ) +
        Real.log (xs 0 + c : ℝ) / Real.log 2 := by
    have h := div_le_div_of_nonneg_right hlog_ineq hl2.le
    dsimp [α]; push_cast at h ⊢
    have hL : ((suffixSum us k j : ℝ) * Real.log 3 + Real.log ((xs j : ℝ) + c)) / Real.log 2 =
        (suffixSum us k j : ℝ) * (Real.log 3 / Real.log 2) +
          Real.log ((xs j : ℝ) + c) / Real.log 2 := by ring
    have hR : (((suffixSum us k j : ℝ) + (suffixSum rs k j : ℝ)) * Real.log 2 +
        Real.log ((xs 0 : ℝ) + c)) / Real.log 2 =
        (suffixSum us k j : ℝ) + (suffixSum rs k j : ℝ) +
          Real.log ((xs 0 : ℝ) + c) / Real.log 2 := by
      field_simp [hl2.ne']
    linarith [h, hL, hR]
  have hkj_pos : (0 : ℝ) < ((k - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (xs 0 + c : ℝ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by
      have h : (1 : ℝ) ≤ ((xs 0 + c : ℕ) : ℝ) := by exact_mod_cast hx0
      push_cast at h; exact h)) hl2.le
  have _hβ := hβ
  have hR_bound : (β - 1) * (Real.log (xs 0 + c : ℝ) / Real.log 2) +
      ((k - j : ℕ) : ℝ) * (α - 1) ≤ ((k - j : ℕ) : ℝ) * (R_b : ℝ) := by
    have hUb_R : ((k - j : ℕ) : ℝ) ≤ (suffixSum us k j : ℝ) := Nat.cast_le.mpr hUb_ge
    have hRb_R : (suffixSum rs k j : ℝ) ≤ ((k - j : ℕ) : ℝ) * (R_b : ℝ) := by
      exact_mod_cast hRb_le
    nlinarith [hdiv, hpeak, hα_gt1, hUb_R, hRb_R, hlog_nn]
  have hfd := div_le_div_of_nonneg_right hR_bound hkj_pos.le
  have hL_eq : ((β - 1) * (Real.log (xs 0 + c : ℝ) / Real.log 2) +
      ((k - j : ℕ) : ℝ) * (α - 1)) / ((k - j : ℕ) : ℝ) =
      ((β - 1) / ((k - j : ℕ) : ℝ)) * (Real.log (xs 0 + c : ℝ) / Real.log 2) + (α - 1) := by
    field_simp [hkj_pos.ne']
  have hR_eq : ((k - j : ℕ) : ℝ) * (R_b : ℝ) / ((k - j : ℕ) : ℝ) = (R_b : ℝ) := by
    field_simp [hkj_pos.ne']
  linarith [hfd, hL_eq, hR_eq]

/-! ## 4. Pure-Integer Bounded-Drop Collapse (`W96-B1a`(iii), `W96-CAVEAT-2`) -/

/-- **`W96-B1a`(iii): Pure-integer bounded-drop collapse (`3^7 > 2^{11}`) with reconciled
`W96-CAVEAT-2` tightened `11`-coeff backward bound.**
For `r_j ≤ R_max` (`0` `Real.log`):
- `4 U < 7 R ≤ 7 R_max k`, `4 S < 11 R ≤ 11 R_max k`,
- `2^{11 u_j + 4(k - 1 - j)} ≤ (x_0 + c)^7 * 2^{7(k - j) R_max}`,
- `2^{7 u_j} ≤ (x_0 + c)^7 * 2^{(k - j)(7 R_max - 4)}`. -/
theorem bounded_drop_pure_int_collapse
    {k Rmax : ℕ} (us rs xs qs : ℕ → ℕ) {c : ℕ}
    (hk : 1 ≤ k) (hRmax : 1 ≤ Rmax)
    (hu : ∀ j < k, 1 ≤ us j) (hr_le : ∀ j < k, rs j ≤ Rmax)
    (hq_pos : ∀ j < k, 1 ≤ qs j)
    (hx_cyc : xs k = xs 0)
    (hq_def : ∀ j < k, xs j + c = 2 ^ us j * qs j)
    (hstep : ∀ j < k, 2 ^ rs j * xs (j + 1) + c = 3 ^ us j * qs j)
    (hcyc : 3 ^ (∑ j ∈ Finset.range k, us j) <
      2 ^ (∑ j ∈ Finset.range k, us j + ∑ j ∈ Finset.range k, rs j)) :
    let U := ∑ j ∈ Finset.range k, us j
    let R := ∑ j ∈ Finset.range k, rs j
    let S := U + R
    (4 * U < 7 * R ∧ 7 * R ≤ 7 * Rmax * k) ∧
    (4 * S < 11 * R ∧ 11 * R ≤ 11 * Rmax * k) ∧
    (∀ j < k,
      2 ^ (11 * us j + 4 * (k - 1 - j)) ≤ (xs 0 + c) ^ 7 * 2 ^ (7 * (k - j) * Rmax) ∧
      2 ^ (7 * us j) ≤ (xs 0 + c) ^ 7 * 2 ^ ((k - j) * (7 * Rmax - 4))) := by
  intro U R S
  have hR_le : R ≤ Rmax * k := by
    have := Finset.sum_le_sum fun j (hj : j ∈ Finset.range k) => hr_le j (Finset.mem_range.mp hj)
    simpa [R, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm] using this
  have h4U : 4 * U < 7 * R := by
    have hpow : 2 ^ (11 * U) < 2 ^ (7 * U + 7 * R) := calc
      2 ^ (11 * U) = (2 ^ 11) ^ U := by rw [← pow_mul]
      _ ≤ (3 ^ 7) ^ U := Nat.pow_le_pow_left (by norm_num : 2 ^ 11 ≤ 3 ^ 7) U
      _ = (3 ^ U) ^ 7 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (2 ^ S) ^ 7 := Nat.pow_lt_pow_left hcyc (by decide)
      _ = 2 ^ (7 * U + 7 * R) := by rw [← pow_mul]; congr 1; dsimp [S]; ring
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow; omega
  have h4S : 4 * S < 11 * R := by dsimp [S]; omega
  refine ⟨⟨h4U, by nlinarith [hR_le]⟩, ⟨h4S, by nlinarith [hR_le]⟩, fun j hj => ?_⟩
  have hback := (cyclic_return_backward_bound us rs xs qs hx_cyc hq_def hstep j hj.le).1
  set Ub := suffixSum us k j
  set Rb := suffixSum rs k j
  have h2u_le : 2 ^ us j ≤ xs j + c := by
    rw [hq_def j hj]; exact Nat.le_mul_of_pos_right _ (hq_pos j hj)
  have hUb_ge_u : us j + (k - 1 - j) ≤ Ub := by
    have hsplit : Ub = us j + ∑ i ∈ Finset.Ico (j + 1) k, us i := by
      unfold Ub suffixSum
      have hmem : j ∈ Finset.Ico j k := Finset.mem_Ico.mpr ⟨le_rfl, hj⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1; congr 1; ext x; simp [Finset.mem_Ico]
    have hrest : k - 1 - j ≤ ∑ i ∈ Finset.Ico (j + 1) k, us i := by
      have := Finset.sum_le_sum fun i (hi : i ∈ Finset.Ico (j + 1) k) => hu i (Finset.mem_Ico.mp hi).2
      have hcard : (Finset.Ico (j + 1) k).card = k - 1 - j := by simp; omega
      simpa [Finset.sum_const, hcard] using this
    omega
  have hRb_le : Rb ≤ (k - j) * Rmax := by
    have := Finset.sum_le_sum fun i (hi : i ∈ Finset.Ico j k) => hr_le i (Finset.mem_Ico.mp hi).2
    simpa [Rb, suffixSum, Finset.sum_const, Nat.card_Ico, smul_eq_mul] using this
  have h7_cancel : 2 ^ (4 * Ub + 7 * us j) ≤ (xs 0 + c) ^ 7 * 2 ^ (7 * Rb) := by
    have hpow : 2 ^ (7 * Ub) * 2 ^ (4 * Ub + 7 * us j) ≤
        2 ^ (7 * Ub) * ((xs 0 + c) ^ 7 * 2 ^ (7 * Rb)) := calc
      2 ^ (7 * Ub) * 2 ^ (4 * Ub + 7 * us j)
          = (2 ^ 11) ^ Ub * (2 ^ us j) ^ 7 := by
            rw [← pow_add, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ (3 ^ 7) ^ Ub * (xs j + c) ^ 7 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num : 2 ^ 11 ≤ 3 ^ 7) Ub)
              (Nat.pow_le_pow_left h2u_le 7)
      _ = (3 ^ Ub * (xs j + c)) ^ 7 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 7 Ub]
      _ ≤ (2 ^ (Ub + Rb) * (xs 0 + c)) ^ 7 := Nat.pow_le_pow_left hback 7
      _ = 2 ^ (7 * Ub) * ((xs 0 + c) ^ 7 * 2 ^ (7 * Rb)) := by
            rw [mul_pow, ← pow_mul, show (Ub + Rb) * 7 = 7 * Ub + 7 * Rb by ring, pow_add]; ring
    exact Nat.le_of_mul_le_mul_left hpow (by positivity)
  have h11 : 2 ^ (11 * us j + 4 * (k - 1 - j)) ≤ (xs 0 + c) ^ 7 * 2 ^ (7 * (k - j) * Rmax) := calc
    2 ^ (11 * us j + 4 * (k - 1 - j))
        ≤ 2 ^ (4 * Ub + 7 * us j) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ (xs 0 + c) ^ 7 * 2 ^ (7 * Rb) := h7_cancel
    _ ≤ (xs 0 + c) ^ 7 * 2 ^ (7 * (k - j) * Rmax) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by nlinarith [hRb_le]))
  have h7 : 2 ^ (7 * us j) ≤ (xs 0 + c) ^ 7 * 2 ^ ((k - j) * (7 * Rmax - 4)) := by
    have hmul : 2 ^ (4 * (k - j)) * 2 ^ (7 * us j) ≤
        2 ^ (4 * (k - j)) * ((xs 0 + c) ^ 7 * 2 ^ ((k - j) * (7 * Rmax - 4))) := by
      have hUb_ge_kj : k - j ≤ Ub := by
        have := Finset.sum_le_sum fun i (hi : i ∈ Finset.Ico j k) => hu i (Finset.mem_Ico.mp hi).2
        simpa [Ub, suffixSum, Finset.sum_const, Nat.card_Ico] using this
      have hexp : 4 * (k - j) + (k - j) * (7 * Rmax - 4) = 7 * (k - j) * Rmax := by
        have h1 : 4 ≤ 7 * Rmax := by omega
        zify [h1]; ring
      calc 2 ^ (4 * (k - j)) * 2 ^ (7 * us j)
          = 2 ^ (4 * (k - j) + 7 * us j) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (4 * Ub + 7 * us j) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ (xs 0 + c) ^ 7 * 2 ^ (7 * Rb) := h7_cancel
        _ ≤ (xs 0 + c) ^ 7 * 2 ^ (7 * (k - j) * Rmax) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by nlinarith [hRb_le]))
        _ = 2 ^ (4 * (k - j)) * ((xs 0 + c) ^ 7 * 2 ^ ((k - j) * (7 * Rmax - 4))) := by
            rw [mul_left_comm, ← pow_add, hexp]
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have _hk := hk
  exact ⟨h11, h7⟩

/-! ## 5. Exact `3`-Adic LTE Exponent Slack (`W96-B1a`(iv)) -/

/-- **`W96-B1a`(iv): Exact `3`-adic LTE exponent slack.**
For even `r_j ≥ 2` and `u_j > 1 + v_3(r_j)`, `v_3(q_{j+1}) = 1 + v_3(r_j)` cuts the `u_{j+1}`
ceiling by `(1 + v_3(r_j)) log₂ 3 ≥ 1.58495` bits. -/
theorem three_adic_lte_u_next_slack
    {uj rj uNext qj qj1 xNext c : ℕ}
    (hc : 1 ≤ c) (hc3 : ¬ 3 ∣ c) (hr2 : 2 ≤ rj) (hrev : Even rj)
    (hlt : 1 + padicValNat 3 rj < uj) (hqj : 1 ≤ qj) (hqj1 : 1 ≤ qj1)
    (heq : 3 ^ uj * qj + c * (2 ^ rj - 1) = 2 ^ (rj + uNext) * qj1)
    (hxNext : xNext + c = 2 ^ uNext * qj1) :
    padicValNat 3 qj1 = 1 + padicValNat 3 rj ∧
    3 ^ (1 + padicValNat 3 rj) * 2 ^ uNext ≤ xNext + c ∧
    (uNext : ℝ) ≤ Real.log (xNext + c : ℝ) / Real.log 2 -
      ((1 + padicValNat 3 rj : ℕ) : ℝ) * (Real.log 3 / Real.log 2) ∧
    (158495 : ℝ) / 100000 < ((1 + padicValNat 3 rj : ℕ) : ℝ) * (Real.log 3 / Real.log 2) := by
  have hv := kcircuit_dual_23adic_mod6_and_3adic_lte.2.2.2 hc hc3 hr2 hrev hlt hqj hqj1 heq
  set v := 1 + padicValNat 3 rj
  have h3v_dvd : 3 ^ v ∣ qj1 := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [← hv, Nat.padicValNat_def, ← Nat.factorization_def qj1 (by decide)]
    exact Nat.ordProj_dvd qj1 3
  have h3v_le : 3 ^ v ≤ qj1 := Nat.le_of_dvd hqj1 h3v_dvd
  have hmul : 3 ^ v * 2 ^ uNext ≤ xNext + c := by
    rw [hxNext, mul_comm]; exact Nat.mul_le_mul_left _ h3v_le
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log ((3 : ℝ) ^ v * (2 : ℝ) ^ uNext) ≤ Real.log (xNext + c : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hmul)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog hl2.le
  have hL : ((v : ℝ) * Real.log 3 + (uNext : ℝ) * Real.log 2) / Real.log 2 =
      (uNext : ℝ) + (v : ℝ) * (Real.log 3 / Real.log 2) := by field_simp [hl2.ne']; ring
  have hv_ge1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (by omega : 1 ≤ v)
  have hα_lb := alpha_log2_three_bounds.1
  refine ⟨hv, hmul, by linarith [hdiv, hL], by nlinarith [hv_ge1, hα_lb]⟩

/-! ## 6. Balanced `k = 3` Wu Crossover `S_min = 382` (`W96-B1a`(v), `W96-CAVEAT-2`) -/

/-- **`W96-B1a`(v): Exact balanced `k = 3` Wu crossover `S_min = 382` under
`HasTwoLogMeasure 9 1`, `c = 1` (`W96-CAVEAT-2`).**
Proves `381 < bal3WuRhs 381`, `∀ S ≥ 382, bal3WuRhs S < S`, `bal3WuRhs 500 < 399`,
and direct contradiction for any balanced `k = 3, c = 1` circuit with `S ≥ 382`. -/
theorem balanced_k3_wu_crossover_382 :
    (381 : ℝ) < bal3WuRhs 381 ∧
    (∀ S : ℕ, 382 ≤ S → bal3WuRhs S < (S : ℝ)) ∧
    bal3WuRhs 500 < (399 : ℝ) ∧
    (∀ {S U x0 : ℕ}, HasTwoLogMeasure 9 1 → 1 ≤ S → U ≤ S → 3 ^ U < 2 ^ S → 1 ≤ x0 →
      (S : ℝ) * Real.log 2 - (U : ℝ) * Real.log 3 < (3 : ℝ) / (x0 : ℝ) →
      (S : ℝ) ≤ 3 * (Real.log 3 / Real.log 2) * (Real.log ((x0 : ℝ) + 1) / Real.log 2) +
        3 / Real.log 2 →
      S ≤ 381) := by
  have hl2_gt : (0.69314 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_lt : Real.log 2 < (0.69315 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hl2_pos : 0 < Real.log 2 := by linarith
  have hα := alpha_log2_three_bounds
  have h54 := cr_log2_five_fourths_bounds
  have h381 : (381 : ℝ) < bal3WuRhs 381 := by
    have hr : (2 : ℝ) ^ 79 * ((12112 : ℝ) / 10000) ≤ 3 * (381 : ℝ) ^ 9 / Real.log 2 + 1 := by
      have h1 : (2 : ℝ) ^ 79 * ((12112 : ℝ) / 10000) ≤ 3 * (381 : ℝ) ^ 9 / (0.69315 : ℝ) := by
        norm_num
      have h2 : 3 * (381 : ℝ) ^ 9 / (0.69315 : ℝ) ≤ 3 * (381 : ℝ) ^ 9 / Real.log 2 :=
        div_le_div_of_nonneg_left (by positivity) hl2_pos hl2_lt.le
      linarith
    have hlog_ge : (79 : ℝ) + (0.2754 : ℝ) ≤
        Real.log (3 * (381 : ℝ) ^ 9 / Real.log 2 + 1) / Real.log 2 := by
      have h1 := Real.log_le_log (by positivity) hr
      rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h1
      have hd : Real.log ((12112 : ℝ) / 10000) / Real.log 2 ≥ (0.2754 : ℝ) := by
        have hq : Real.log ((12112 : ℝ) / 10000) =
            Real.log ((5 : ℝ) / 4) + Real.log (((12112 : ℝ) / 10000) / ((5 : ℝ) / 4)) := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
        have hinv := Real.log_le_sub_one_of_pos
          (by norm_num : (0 : ℝ) < (((12112 : ℝ) / 10000) / ((5 : ℝ) / 4))⁻¹)
        rw [Real.log_inv] at hinv
        have hlb : -(0.0321 : ℝ) ≤ Real.log (((12112 : ℝ) / 10000) / ((5 : ℝ) / 4)) := by
          norm_num at hinv; linarith
        have hdiv_lb : -(0.0321 : ℝ) / Real.log 2 ≥ -(0.0321 : ℝ) / (0.69314 : ℝ) := by
          have : (0.0321 : ℝ) / Real.log 2 ≤ (0.0321 : ℝ) / (0.69314 : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl2_gt.le
          rw [neg_div, neg_div]; linarith
        rw [hq, add_div]; linarith [h54.1, div_le_div_of_nonneg_right hlb hl2_pos.le, hdiv_lb]
      have hdv := div_le_div_of_nonneg_right h1 hl2_pos.le
      rw [add_div, mul_div_cancel_right₀ _ hl2_pos.ne'] at hdv
      push_cast at hdv; linarith [hd, hdv]
    unfold bal3WuRhs
    have hinv_l2 : (3 : ℝ) / (0.69315 : ℝ) ≤ 3 / Real.log 2 :=
      div_le_div_of_nonneg_left (by norm_num) hl2_pos hl2_lt.le
    nlinarith [hα.1, hlog_ge, hinv_l2]
  have h382 : bal3WuRhs 382 < (381.45 : ℝ) := by
    have hr : 3 * (382 : ℝ) ^ 9 / Real.log 2 + 1 ≤ (2 : ℝ) ^ 79 * ((12403 : ℝ) / 10000) := by
      have h1 : 3 * (382 : ℝ) ^ 9 / Real.log 2 ≤ 3 * (382 : ℝ) ^ 9 / (0.69314 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hl2_gt.le
      have h2 : 3 * (382 : ℝ) ^ 9 / (0.69314 : ℝ) + 1 ≤ (2 : ℝ) ^ 79 * ((12403 : ℝ) / 10000) := by
        norm_num
      linarith
    have hlog_le : Real.log (3 * (382 : ℝ) ^ 9 / Real.log 2 + 1) / Real.log 2 ≤
        (79 : ℝ) + (0.3110 : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hr
      rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h1
      have hd : Real.log ((12403 : ℝ) / 10000) / Real.log 2 ≤ (0.3110 : ℝ) := by
        have hq : Real.log ((12403 : ℝ) / 10000) =
            Real.log ((5 : ℝ) / 4) + Real.log (((12403 : ℝ) / 10000) / ((5 : ℝ) / 4)) := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
        have hub := Real.log_le_sub_one_of_pos
          (by norm_num : (0 : ℝ) < ((12403 : ℝ) / 10000) / ((5 : ℝ) / 4))
        have hub' : Real.log (((12403 : ℝ) / 10000) / ((5 : ℝ) / 4)) ≤ -(0.0077 : ℝ) := by
          norm_num at hub; linarith
        have hdiv_ub : -(0.0077 : ℝ) / Real.log 2 ≤ -(0.0077 : ℝ) / (0.69315 : ℝ) := by
          have : (0.0077 : ℝ) / (0.69315 : ℝ) ≤ (0.0077 : ℝ) / Real.log 2 :=
            div_le_div_of_nonneg_left (by norm_num) hl2_pos hl2_lt.le
          rw [neg_div, neg_div]; linarith
        rw [hq, add_div]; linarith [h54.2, div_le_div_of_nonneg_right hub' hl2_pos.le, hdiv_ub]
      have hdv := div_le_div_of_nonneg_right h1 hl2_pos.le
      rw [add_div, mul_div_cancel_right₀ _ hl2_pos.ne'] at hdv
      push_cast at hdv; linarith [hd, hdv]
    unfold bal3WuRhs
    have hinv_l2 : 3 / Real.log 2 ≤ (3 : ℝ) / (0.69314 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl2_gt.le
    nlinarith [hα.2, hlog_le, hinv_l2]
  have hall_ge : ∀ S : ℕ, 382 ≤ S → bal3WuRhs S < (S : ℝ) := fun S hS => by
    have hSR : (382 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hrat_ge : (1 : ℝ) ≤ (S : ℝ) / 382 := (one_le_div (by norm_num)).mpr hSR
    have hpow_ge : (1 : ℝ) ≤ ((S : ℝ) / 382) ^ 9 := one_le_pow₀ hrat_ge
    have harg_le : 3 * (S : ℝ) ^ 9 / Real.log 2 + 1 ≤
        ((S : ℝ) / 382) ^ 9 * (3 * (382 : ℝ) ^ 9 / Real.log 2 + 1) := by
      have : ((S : ℝ) / 382) ^ 9 * (3 * (382 : ℝ) ^ 9 / Real.log 2) =
          3 * (S : ℝ) ^ 9 / Real.log 2 := by ring
      linarith
    have hlog_le := Real.log_le_log (by positivity) harg_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_le
    have hlin := Real.log_le_sub_one_of_pos (by positivity : 0 < (S : ℝ) / 382)
    have hstep : bal3WuRhs S ≤ bal3WuRhs 382 +
        3 * (Real.log 3 / Real.log 2) * (9 * ((S : ℝ) / 382 - 1) / Real.log 2) := by
      unfold bal3WuRhs
      have hdv := div_le_div_of_nonneg_right hlog_le hl2_pos.le
      rw [add_div] at hdv
      have hα_pos : 0 < Real.log 3 / Real.log 2 := by linarith [hα.1]
      have hlog_sub : 9 * Real.log ((S : ℝ) / 382) / Real.log 2 ≤
          9 * ((S : ℝ) / 382 - 1) / Real.log 2 :=
        div_le_div_of_nonneg_right (by linarith [hlin]) hl2_pos.le
      push_cast at hdv hlog_sub ⊢
      nlinarith [hdv, hlog_sub, hα_pos]
    have hcoef : 3 * (Real.log 3 / Real.log 2) * 9 / (382 * Real.log 2) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith [hα.2, hl2_gt]
    have hdiff : 3 * (Real.log 3 / Real.log 2) * (9 * ((S : ℝ) / 382 - 1) / Real.log 2) =
        (3 * (Real.log 3 / Real.log 2) * 9 / (382 * Real.log 2)) * ((S : ℝ) - 382) := by
      field_simp [hl2_pos.ne']
    nlinarith [hstep, h382, hcoef, hdiff, hSR]
  have h500 : bal3WuRhs 500 < (399 : ℝ) := by
    have hr : 3 * (500 : ℝ) ^ 9 / Real.log 2 + 1 ≤ (2 : ℝ) ^ 83 * ((875 : ℝ) / 1000) := by
      have h1 : 3 * (500 : ℝ) ^ 9 / Real.log 2 ≤ 3 * (500 : ℝ) ^ 9 / (0.69314 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hl2_gt.le
      have h2 : 3 * (500 : ℝ) ^ 9 / (0.69314 : ℝ) + 1 ≤ (2 : ℝ) ^ 83 * ((875 : ℝ) / 1000) := by
        norm_num
      linarith
    have hlog_le : Real.log (3 * (500 : ℝ) ^ 9 / Real.log 2 + 1) / Real.log 2 ≤
        (83 : ℝ) - (0.18 : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hr
      rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h1
      have hub := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (875 : ℝ) / 1000)
      have hub' : Real.log ((875 : ℝ) / 1000) / Real.log 2 ≤ -(0.18 : ℝ) := by
        have hub_val : Real.log ((875 : ℝ) / 1000) ≤ -(0.125 : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (875 : ℝ) / 1000)
          linarith
        rw [div_le_iff₀ hl2_pos]; nlinarith [hub_val, hl2_lt]
      have hdv := div_le_div_of_nonneg_right h1 hl2_pos.le
      rw [add_div, mul_div_cancel_right₀ _ hl2_pos.ne'] at hdv
      push_cast at hdv; linarith [hdv, hub']
    unfold bal3WuRhs
    have hinv_l2 : 3 / Real.log 2 ≤ (3 : ℝ) / (0.69314 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl2_gt.le
    -- 3 * 1.58498 * 82.82 + 3/0.69314 = 398.132 < 399
    have hbound : 3 * (158498 / 100000 : ℝ) * (83 - 0.18) + 3 / (0.69314 : ℝ) < 399 := by norm_num
    nlinarith [hα.2, hlog_le, hinv_l2, hbound]
  refine ⟨h381, hall_ge, h500, fun {S U x0} hmeas hS hUS hcyc hx0 hgap hbal => ?_⟩
  by_contra hgt; push Not at hgt
  have hx0_le_raw : (x0 : ℝ) ≤ (3 : ℝ) * (1 : ℝ) * (1 : ℝ) * (S : ℝ) ^ (9 : ℝ) :=
    (kcircuit_pure_int_growth_and_zero_schlickewei_finiteness.2.2
      hmeas (k := 3) (by decide) (c := 1) (by decide) hx0 hS hUS hcyc
      (by simpa using hgap)).1
  have hx0_le : (x0 : ℝ) ≤ 3 * (S : ℝ) ^ 9 / Real.log 2 := by
    have h1 : (x0 : ℝ) ≤ 3 * (S : ℝ) ^ 9 := by
      rw [show (S : ℝ) ^ (9 : ℝ) = (S : ℝ) ^ (9 : ℕ) by norm_cast] at hx0_le_raw
      linarith
    have h2 : 3 * (S : ℝ) ^ 9 ≤ 3 * (S : ℝ) ^ 9 / Real.log 2 := by
      rw [le_div_iff₀ hl2_pos]
      have hs_nn : (0 : ℝ) ≤ 3 * (S : ℝ) ^ 9 := by positivity
      calc 3 * (S : ℝ) ^ 9 * Real.log 2
          ≤ 3 * (S : ℝ) ^ 9 * 1 := mul_le_mul_of_nonneg_left (by linarith [hl2_lt]) hs_nn
        _ = 3 * (S : ℝ) ^ 9 := mul_one _
    exact h1.trans h2
  have hS_le_wu : (S : ℝ) ≤ bal3WuRhs S := by
    have hlog := Real.log_le_log (by positivity) (by linarith [hx0_le] :
      (x0 : ℝ) + 1 ≤ 3 * (S : ℝ) ^ 9 / Real.log 2 + 1)
    have hα_pos : 0 < Real.log 3 / Real.log 2 := by linarith [hα.1]
    unfold bal3WuRhs
    have hd := div_le_div_of_nonneg_right hlog hl2_pos.le
    nlinarith [hbal, hd, hα_pos]
  linarith [hall_ge S hgt, hS_le_wu]

/-! ## 7. Non-Vacuity & Multi-Foil Witnesses (`W96-B1a`) -/

/-- Exact non-vacuity and multi-foil witnesses for `W96-B1a`:
positive cycles `3x + 1@1`, `3x + 5@23`, `3x + 13@319` pass `4 U < 7 R`, `4 S < 11 R`, and the
tightened `11`-coeff backward bound; negative-`c` foils `3x - 1@1, 5, 17` fail `4 U < 7 R`. -/
theorem w96_b1a_nonvacuity_and_foil_witnesses :
    (4 * 1 < 7 * 1 ∧ 4 * 2 < 11 * 1 ∧ 2 ^ (11 * 1 + 4 * 0) ≤ (1 + 1) ^ 7 * 2 ^ (7 * 1 * 1)) ∧
    (4 * 3 < 7 * 2 ∧ 4 * 5 < 11 * 2 ∧ 2 ^ (11 * 2 + 4 * 1) ≤ (23 + 5) ^ 7 * 2 ^ (7 * 2 * 1)) ∧
    (4 * 5 < 7 * 3 ∧ 4 * 8 < 11 * 3 ∧ 2 ^ (11 * 2 + 4 * 2) ≤ (319 + 13) ^ 7 * 2 ^ (7 * 3 * 1)) ∧
    (¬ (4 * 1 < 7 * 0) ∧ ¬ (4 * 2 < 7 * 1) ∧ ¬ (4 * 7 < 7 * 4)) ∧
    (7 * 2 * 10 = 4 * 35 ∧ 11 * 2 * 10 = 4 * 55) := by
  decide

end

end CollatzAnalytic.CyclicReturnBoundedDropBase

/- APAF Bioinformatics | CyclicReturnBoundedDropBase.lean | Approved | 2026-12-30 -/
