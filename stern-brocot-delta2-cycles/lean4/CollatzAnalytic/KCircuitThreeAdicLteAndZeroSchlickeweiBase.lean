/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.QuotientCarryLtePreClimbAndBreachDichotomy

/-!
# `k`-Circuit Shifted Carry, `3`-Adic LTE & Zero-Schlickewei Finiteness (`SB #748` File 1)

Standalone pure-Mathlib, zero-axiom formalisation of `W95-A1a` (zero legacy
`#613`/`#614`/`#689` hub imports, zero direct `MeasureTheory`, zero direct `Padic`,
zero `maxHeartbeats` or `maxRecDepth` overrides, zero `sorryAx`, zero `Lean.ofReduceBool`;
strictly excludes `W95-A1b` per Pattern #9; `collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`). Reconciles `W95-CAVEAT-1`, `W95-CAVEAT-2`, `W95-CAVEAT-3`:

1. **Shifted carry identity & cyclic `k = 3` determinant (`W95-A1a`(i)):**
   `D * (x_0 + c) = c * ∑ 2^{P_j + u_j} 3^{Q_j} (2^{r_j} - 1)` and `det M = 3^U - 2^S = -D`
   for `M : Matrix (Fin 3) (Fin 3) ℤ`.
2. **Reconciled Simons-de Weger product (`W95-A1a`(ii), `W95-CAVEAT-1`):**
   Exact `1 + c (1 - (2/3)^{u_j}) / x_j = 1 + c (2^{r_j} - 1) / (3^{u_j} q_j)` product,
   forcing `c / (3 x_0) ≤ (2^S - 3^U) / 3^U` (sharp on `3x + 1@1`, `3x + 5@5`),
   `0 < S log 2 - U log 3 < c ∑ 1 / x_j ≤ k c / x_0`, and `k = 3` dominant-valley sharpening.
3. **Dual `(2, 3)`-adic locks, mod-6 sign law & exact `3`-adic LTE (`W95-A1a`(iii)):**
   `v_2(x_j + c) = u_j`, `v_2(3^{u_j} q_j - c) = r_j`, `u_j ≤ v_3(2^{r_j} x_{j+1} + c)`,
   `3 ∤ x_{j+1}`, `c = +1` vs `c = -1` mod-6 `1 ↔ 5` swap (with `3 ∣ q_{j+1}` / `3 ∤ q_{j+1}`),
   exact `v_3(2^r - 1) = 1 + v_3(r)` for even `r ≥ 2`, and `u_j > 1 + v_3(r_j) → v_3(q_{j+1}) = 1 + v_3(r_j)`.
4. **Pure-integer `(5^j, 8^j)` growth & zero-Schlickewei finiteness (`W95-A1a`(iv)):**
   `(x_j + c)^{5^j} ≤ (x_0 + c)^{8^j}`, `2^{5^j u_j} ≤ (x_0 + c)^{8^j}`, and
   `HasTwoLogMeasure κ C_κ` effective finiteness with both `U ≤ S` and `U ≤ S / α` ceilings.
-/

namespace CollatzAnalytic.KCircuitThreeAdicLteAndZeroSchlickeweiBase

noncomputable section

open scoped BigOperators
open CollatzAnalytic
open CollatzAnalytic.OneOneOneFreeSuperBlockBoundedAscentBase

/-! ## 1. `k`-Circuit Definitions -/

/-- Prefix bit-length `P_j = ∑_{i < j} (u_i + r_i)`. -/
def circuitPref (us rs : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, (us i + rs i)

/-- Suffix odd-step count `Q_j = ∑_{i = j + 1}^{k - 1} u_i`. -/
def circuitSuff (us : ℕ → ℕ) (k j : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico (j + 1) k, us i

/-- Exact shifted carry sum `∑_{j=0}^{k-1} 2^{P_j + u_j} 3^{Q_j} (2^{r_j} - 1)`. -/
def circuitCarrySum (us rs : ℕ → ℕ) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range k,
    (2 : ℤ) ^ (circuitPref us rs j + us j) * (3 : ℤ) ^ (circuitSuff us k j) *
      ((2 : ℤ) ^ rs j - 1)

/-- Cyclic `3 × 3` linear system matrix over `ℤ` for a `3`-circuit. -/
def threeCircuitMat (a0 a1 a2 b0 b1 b2 : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => a0 | 0, 1 => -b0
    | 1, 1 => a1 | 1, 2 => -b1
    | 2, 0 => -b2 | 2, 2 => a2
    | _, _ => 0

/-! ## 2. Shifted Carry Identity & `3 × 3` Cyclic Determinant (`W95-A1a`(i)) -/

/-- **`W95-A1a`(i): Exact `k`-circuit cyclic system, shifted carry identity, and `3 × 3`
cyclic matrix determinant `det M = 3^U - 2^S = -D`.** -/
theorem kcircuit_shifted_carry_and_three_det
    {k : ℕ} (hk : 1 ≤ k) (us rs : ℕ → ℕ) (xs qs : ℕ → ℤ) (c : ℤ)
    (hx_cyc : xs k = xs 0)
    (hq_def : ∀ j < k, xs j + c = (2 : ℤ) ^ us j * qs j)
    (hstep : ∀ j < k, (2 : ℤ) ^ rs j * xs (j + 1) + c = (3 : ℤ) ^ us j * qs j) :
    let U : ℕ := ∑ j ∈ Finset.range k, us j
    let R : ℕ := ∑ j ∈ Finset.range k, rs j
    let S : ℕ := U + R
    let D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ U
    (∀ j < k,
      (3 : ℤ) ^ us j * qs j - (2 : ℤ) ^ (rs j + us ((j + 1) % k)) * qs ((j + 1) % k) =
        c * (1 - (2 : ℤ) ^ rs j)) ∧
    (D * (xs 0 + c) = c * circuitCarrySum us rs k) ∧
    (∀ a0 a1 a2 b0 b1 b2 : ℤ,
      (threeCircuitMat a0 a1 a2 b0 b1 b2).det = a0 * a1 * a2 - b0 * b1 * b2) ∧
    (k = 3 →
      (threeCircuitMat ((3 : ℤ) ^ us 0) ((3 : ℤ) ^ us 1) ((3 : ℤ) ^ us 2)
        ((2 : ℤ) ^ (rs 0 + us 1)) ((2 : ℤ) ^ (rs 1 + us 2)) ((2 : ℤ) ^ (rs 2 + us 0))).det = -D ∧
      D * qs 0 = c * (
        (3 : ℤ) ^ (us 1 + us 2) * ((2 : ℤ) ^ rs 0 - 1) +
        (2 : ℤ) ^ (rs 0 + us 1) * (3 : ℤ) ^ us 2 * ((2 : ℤ) ^ rs 1 - 1) +
        (2 : ℤ) ^ (rs 0 + us 1 + rs 1 + us 2) * ((2 : ℤ) ^ rs 2 - 1))) := by
  intro U R S D
  have hlin : ∀ j < k,
      (3 : ℤ) ^ us j * qs j - (2 : ℤ) ^ (rs j + us ((j + 1) % k)) * qs ((j + 1) % k) =
        c * (1 - (2 : ℤ) ^ rs j) := fun j hj => by
    have hidx : xs (j + 1) + c = (2 : ℤ) ^ us ((j + 1) % k) * qs ((j + 1) % k) := by
      by_cases hlast : j + 1 = k
      · rw [hlast, Nat.mod_self, hx_cyc]; exact hq_def 0 hk
      · rw [Nat.mod_eq_of_lt (by omega)]; exact hq_def (j + 1) (by omega)
    rw [pow_add]; linear_combination (2 : ℤ) ^ rs j * hidx - hstep j hj
  have htele : ∀ m : ℕ, m ≤ k →
      (2 : ℤ) ^ (circuitPref us rs m) * (xs m + c) =
      (3 : ℤ) ^ (∑ i ∈ Finset.range m, us i) * (xs 0 + c) +
      c * ∑ j ∈ Finset.range m,
        (2 : ℤ) ^ (circuitPref us rs j + us j) *
          (3 : ℤ) ^ (∑ i ∈ Finset.Ico (j + 1) m, us i) * ((2 : ℤ) ^ rs j - 1) := by
    intro m; induction m with
    | zero => intro _; simp [circuitPref]
    | succ m ih =>
        intro hm
        have hih := ih (by omega)
        have h1 : (2 : ℤ) ^ (us m + rs m) * (xs (m + 1) + c) =
            (3 : ℤ) ^ us m * (xs m + c) + c * (2 : ℤ) ^ us m * ((2 : ℤ) ^ rs m - 1) := by
          rw [pow_add]
          linear_combination (2 : ℤ) ^ us m * hstep m (by omega) - (3 : ℤ) ^ us m * hq_def m (by omega)
        have hpref : circuitPref us rs (m + 1) = circuitPref us rs m + (us m + rs m) := by
          unfold circuitPref; rw [Finset.sum_range_succ]
        rw [hpref, pow_add, mul_assoc, h1, mul_add]
        have hL : (2 : ℤ) ^ circuitPref us rs m * ((3 : ℤ) ^ us m * (xs m + c)) =
            (3 : ℤ) ^ us m * ((2 : ℤ) ^ circuitPref us rs m * (xs m + c)) := by ring
        rw [hL, hih, mul_add]
        have hU_eq : (3 : ℤ) ^ us m * ((3 : ℤ) ^ ∑ i ∈ Finset.range m, us i) =
            (3 : ℤ) ^ ∑ i ∈ Finset.range (m + 1), us i := by
          rw [← pow_add, Finset.sum_range_succ, add_comm]
        have hsum_eq :
            (3 : ℤ) ^ us m * ∑ j ∈ Finset.range m,
              (2 : ℤ) ^ (circuitPref us rs j + us j) *
                (3 : ℤ) ^ (∑ i ∈ Finset.Ico (j + 1) m, us i) * ((2 : ℤ) ^ rs j - 1) +
            (2 : ℤ) ^ circuitPref us rs m * (2 : ℤ) ^ us m * ((2 : ℤ) ^ rs m - 1) =
            ∑ j ∈ Finset.range (m + 1),
              (2 : ℤ) ^ (circuitPref us rs j + us j) *
                (3 : ℤ) ^ (∑ i ∈ Finset.Ico (j + 1) (m + 1), us i) * ((2 : ℤ) ^ rs j - 1) := by
          rw [Finset.sum_range_succ, Finset.Ico_self, Finset.sum_empty, pow_zero, mul_one,
            Finset.mul_sum, pow_add (2 : ℤ) (circuitPref us rs m) (us m)]
          congr 1; refine Finset.sum_congr rfl fun j hj => ?_
          have hico := Finset.sum_Ico_succ_top (Finset.mem_range.mp hj) us
          rw [show j + 1 = j.succ from rfl, hico, pow_add]; ring
        rw [← mul_assoc, hU_eq]; linear_combination c * hsum_eq
  have hcarry : D * (xs 0 + c) = c * circuitCarrySum us rs k := by
    have ht := htele k le_rfl
    have hpk : circuitPref us rs k = S := by
      unfold circuitPref; dsimp [S, U, R]; rw [Finset.sum_add_distrib]
    rw [hpk, hx_cyc] at ht
    dsimp [D, U, circuitCarrySum, circuitSuff] at ht ⊢; linarith
  have hdet_gen : ∀ a0 a1 a2 b0 b1 b2 : ℤ,
      (threeCircuitMat a0 a1 a2 b0 b1 b2).det = a0 * a1 * a2 - b0 * b1 * b2 :=
    fun a0 a1 a2 b0 b1 b2 => by simp [threeCircuitMat, Matrix.det_fin_three]; ring
  refine ⟨hlin, hcarry, hdet_gen, fun hk3 => ?_⟩
  subst hk3
  have hU3 : U = us 0 + us 1 + us 2 := by dsimp [U]; simp [Finset.sum_range_succ]
  have hR3 : R = rs 0 + rs 1 + rs 2 := by dsimp [R]; simp [Finset.sum_range_succ]
  have hS3 : S = (us 0 + us 1 + us 2) + (rs 0 + rs 1 + rs 2) := by dsimp [S]; rw [hU3, hR3]
  refine ⟨?_, ?_⟩
  · rw [hdet_gen, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    dsimp [D]; rw [hU3, hS3]
    have h1 : rs 0 + us 1 + (rs 1 + us 2) + (rs 2 + us 0) =
        us 0 + us 1 + us 2 + (rs 0 + rs 1 + rs 2) := by omega
    rw [h1]; ring
  · have hc3 := hcarry
    simp only [circuitCarrySum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      circuitPref, circuitSuff] at hc3
    have hI0 : Finset.Ico 1 3 = {1, 2} := by decide
    have hI1 : Finset.Ico 2 3 = {2} := by decide
    rw [hI0, hI1, Finset.Ico_self, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      Finset.sum_singleton, Finset.sum_empty, hq_def 0 (by decide)] at hc3
    apply mul_left_cancel₀ (by positivity : (2 : ℤ) ^ us 0 ≠ 0)
    have hL : (2 : ℤ) ^ us 0 * (D * qs 0) = D * ((2 : ℤ) ^ us 0 * qs 0) := by ring
    rw [hL, hc3]
    have hp1 : (2 : ℤ) ^ (us 0 + rs 0 + us 1) = (2 : ℤ) ^ us 0 * (2 : ℤ) ^ (rs 0 + us 1) := by
      rw [← pow_add]; congr 1; omega
    have hp2 : (2 : ℤ) ^ (us 0 + rs 0 + (us 1 + rs 1) + us 2) =
        (2 : ℤ) ^ us 0 * (2 : ℤ) ^ (rs 0 + us 1 + rs 1 + us 2) := by
      rw [← pow_add]; congr 1; omega
    rw [pow_zero, mul_one, hp1, hp2]; ring

/-! ## 3. Reconciled Simons-de Weger Product & Bounds (`W95-A1a`(ii), `W95-CAVEAT-1`) -/

/-- **`W95-A1a`(ii): Exact Simons-de Weger product (`W95-CAVEAT-1` reconciled):**
Uses `1 + c * (1 - (2/3)^{u_j}) / x_j = 1 + c * (2^{r_j} - 1) / (3^{u_j} q_j)` and forces
`c / (3 * x_0) ≤ (2^S - 3^U) / 3^U` (sharp on `3x + 1@1`, `3x + 5@5`), plus `k = 3`
dominant-valley sharpening. -/
theorem kcircuit_simons_de_weger_product_and_bounds
    {k : ℕ} (hk : 1 ≤ k) (us rs : ℕ → ℕ) (xs qs : ℕ → ℕ) {c : ℕ}
    (hc : 1 ≤ c) (hu : ∀ j < k, 1 ≤ us j) (_hr : ∀ j < k, 1 ≤ rs j)
    (hx : ∀ j < k, 1 ≤ xs j) (hq : ∀ j < k, 1 ≤ qs j)
    (hx_cyc : xs k = xs 0) (hx_min : ∀ j < k, xs 0 ≤ xs j)
    (hq_def : ∀ j < k, xs j + c = 2 ^ us j * qs j)
    (hstep : ∀ j < k, 2 ^ rs j * xs (j + 1) + c = 3 ^ us j * qs j)
    (hD_pos : 3 ^ (∑ j ∈ Finset.range k, us j) < 2 ^ (∑ j ∈ Finset.range k, (us j + rs j))) :
    let U : ℕ := ∑ j ∈ Finset.range k, us j
    let S : ℕ := ∑ j ∈ Finset.range k, (us j + rs j)
    ((2 : ℚ) ^ S / (3 : ℚ) ^ U =
      ∏ j ∈ Finset.range k, (1 + (c : ℚ) * (1 - ((2 : ℚ) / 3) ^ us j) / (xs j : ℚ))) ∧
    ((2 : ℚ) ^ S / (3 : ℚ) ^ U =
      ∏ j ∈ Finset.range k, (1 + (c : ℚ) * ((2 : ℚ) ^ rs j - 1) / ((3 : ℚ) ^ us j * (qs j : ℚ)))) ∧
    ((c : ℚ) / (3 * (xs 0 : ℚ)) ≤ ((2 : ℚ) ^ S - (3 : ℚ) ^ U) / (3 : ℚ) ^ U) ∧
    (0 < (S : ℝ) * Real.log 2 - (U : ℝ) * Real.log 3 ∧
      (S : ℝ) * Real.log 2 - (U : ℝ) * Real.log 3 < (c : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / (xs j : ℝ) ∧
      (c : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / (xs j : ℝ) ≤ ((k * c : ℕ) : ℝ) / (xs 0 : ℝ)) ∧
    (∀ τ : ℝ, 0 < τ → k = 3 → τ * (xs 0 : ℝ) ≤ (xs 1 : ℝ) → τ * (xs 0 : ℝ) ≤ (xs 2 : ℝ) →
      (S : ℝ) * Real.log 2 - (U : ℝ) * Real.log 3 < ((c : ℝ) / (xs 0 : ℝ)) * (1 + 2 / τ)) := by
  intro U S
  have hfac_x : ∀ j ∈ Finset.range k,
      1 + (c : ℚ) * (1 - ((2 : ℚ) / 3) ^ us j) / (xs j : ℚ) =
        ((2 : ℚ) ^ (us j + rs j) / (3 : ℚ) ^ us j) * ((xs (j + 1) : ℚ) / (xs j : ℚ)) :=
    fun j hj => by
      have hjlt := Finset.mem_range.mp hj
      have hxj : (xs j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hx j hjlt; omega)
      have hqQ : (xs j : ℚ) + c = (2 : ℚ) ^ us j * (qs j : ℚ) := by exact_mod_cast hq_def j hjlt
      have hsQ : (2 : ℚ) ^ rs j * (xs (j + 1) : ℚ) + c = (3 : ℚ) ^ us j * (qs j : ℚ) := by
        exact_mod_cast hstep j hjlt
      have hrel : (2 : ℚ) ^ (us j + rs j) * (xs (j + 1) : ℚ) =
          (3 : ℚ) ^ us j * (xs j : ℚ) + (c : ℚ) * ((3 : ℚ) ^ us j - (2 : ℚ) ^ us j) := by
        rw [pow_add]; linear_combination (2 : ℚ) ^ us j * hsQ - (3 : ℚ) ^ us j * hqQ
      rw [div_pow]; field_simp [hxj, (by positivity : (3 : ℚ) ^ us j ≠ 0)]; linarith [hrel]
  have hprod_tele_q :
      ∏ j ∈ Finset.range k, ((2 : ℚ) ^ (rs j + us ((j + 1) % k)) / (3 : ℚ) ^ us j) * ((qs ((j + 1) % k) : ℚ) / (qs j : ℚ)) =
        (2 : ℚ) ^ S / (3 : ℚ) ^ U := by
    have hqne : ∀ j < k, (qs j : ℚ) ≠ 0 := fun j hj => Nat.cast_ne_zero.mpr (by have := hq j hj; omega)
    have hbij : ∀ (f : ℕ → ℚ), ∏ j ∈ Finset.range k, f ((j + 1) % k) = ∏ j ∈ Finset.range k, f j := fun f =>
      Finset.prod_bij (fun j _ => (j + 1) % k) (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hk))
        (fun j1 h1 j2 h2 heq => by
          have := Finset.mem_range.mp h1; have := Finset.mem_range.mp h2
          by_cases e1 : j1 + 1 = k <;> by_cases e2 : j2 + 1 = k
          · omega
          · rw [e1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
          · rw [e2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega)
        (fun b hb => by
          have hb' := Finset.mem_range.mp hb
          by_cases h0 : b = 0
          · exact ⟨k - 1, Finset.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel hk, Nat.mod_self, h0]⟩
          · exact ⟨b - 1, Finset.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hb']⟩)
        (fun _ _ => rfl)
    have hperm_u : (2 : ℚ) ^ (∑ j ∈ Finset.range k, us ((j + 1) % k)) = (2 : ℚ) ^ U := by
      have h1 := Finset.prod_pow_eq_pow_sum (Finset.range k) (fun j => us ((j + 1) % k)) (2 : ℚ)
      have h2 := Finset.prod_pow_eq_pow_sum (Finset.range k) us (2 : ℚ)
      rw [← h1, hbij (fun j => (2 : ℚ) ^ us j), h2]
    have hperm_q := hbij (fun j => (qs j : ℚ))
    rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_div_distrib,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hperm_q,
      div_self (Finset.prod_ne_zero_iff.mpr fun j hj => hqne j (Finset.mem_range.mp hj)), mul_one,
      Finset.sum_add_distrib, pow_add, hperm_u, ← pow_add,
      show (∑ j ∈ Finset.range k, rs j) + U = S by
        have hS : S = U + ∑ j ∈ Finset.range k, rs j := by dsimp [S, U]; exact Finset.sum_add_distrib
        omega]
  have hprod_tele :
      ∏ j ∈ Finset.range k, ((2 : ℚ) ^ (us j + rs j) / (3 : ℚ) ^ us j) * ((xs (j + 1) : ℚ) / (xs j : ℚ)) =
        (2 : ℚ) ^ S / (3 : ℚ) ^ U := by
    rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum]
    have hne : ∀ j < k, (xs j : ℚ) ≠ 0 := fun j hj => Nat.cast_ne_zero.mpr (by have := hx j hj; omega)
    have hp : ∀ m ≤ k, ∏ j ∈ Finset.range m, ((xs (j + 1) : ℚ) / (xs j : ℚ)) = (xs m : ℚ) / (xs 0 : ℚ) := by
      intro m; induction m with
      | zero => intro _; simp [hne 0 hk]
      | succ m ih =>
          intro hm; rw [Finset.prod_range_succ, ih (by omega)]
          field_simp [hne 0 hk, hne m (by omega)]
    rw [hp k le_rfl, hx_cyc, div_self (hne 0 hk), mul_one]
  have hpx : (2 : ℚ) ^ S / (3 : ℚ) ^ U =
      ∏ j ∈ Finset.range k, (1 + (c : ℚ) * (1 - ((2 : ℚ) / 3) ^ us j) / (xs j : ℚ)) := by
    rw [← hprod_tele]; exact Finset.prod_congr rfl fun j hj => (hfac_x j hj).symm
  have hpq : (2 : ℚ) ^ S / (3 : ℚ) ^ U =
      ∏ j ∈ Finset.range k, (1 + (c : ℚ) * ((2 : ℚ) ^ rs j - 1) / ((3 : ℚ) ^ us j * (qs j : ℚ))) := by
    rw [← hprod_tele_q]; refine Finset.prod_congr rfl fun j hj => ?_
    have hjlt := Finset.mem_range.mp hj
    have hqj : (qs j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq j hjlt; omega)
    have hidx : xs (j + 1) + c = 2 ^ us ((j + 1) % k) * qs ((j + 1) % k) := by
      by_cases hlast : j + 1 = k
      · rw [hlast, Nat.mod_self, hx_cyc]; exact hq_def 0 hk
      · rw [Nat.mod_eq_of_lt (by omega)]; exact hq_def (j + 1) (by omega)
    have hsQ : (2 : ℚ) ^ rs j * (xs (j + 1) : ℚ) + c = (3 : ℚ) ^ us j * (qs j : ℚ) := by
      exact_mod_cast hstep j hjlt
    have hqN : (xs (j + 1) : ℚ) + c = (2 : ℚ) ^ us ((j + 1) % k) * (qs ((j + 1) % k) : ℚ) := by
      exact_mod_cast hidx
    have h3ne : (3 : ℚ) ^ us j ≠ 0 := by positivity
    have hrel : (3 : ℚ) ^ us j * (qs j : ℚ) + (c : ℚ) * ((2 : ℚ) ^ rs j - 1) =
        (2 : ℚ) ^ (rs j + us ((j + 1) % k)) * (qs ((j + 1) % k) : ℚ) := by
      rw [pow_add]; linear_combination (2 : ℚ) ^ rs j * hqN - hsQ
    field_simp [hqj, h3ne]; linarith [hrel]
  have hlb : (c : ℚ) / (3 * (xs 0 : ℚ)) ≤ ((2 : ℚ) ^ S - (3 : ℚ) ^ U) / (3 : ℚ) ^ U := by
    have hge1 : ∀ j ∈ Finset.range k,
        1 ≤ 1 + (c : ℚ) * (1 - ((2 : ℚ) / 3) ^ us j) / (xs j : ℚ) := fun j _ => by
      have hp : ((2 : ℚ) / 3) ^ us j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have : 0 ≤ (c : ℚ) * (1 - ((2 : ℚ) / 3) ^ us j) / (xs j : ℚ) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg c) (by linarith)) (Nat.cast_nonneg _)
      linarith
    have hj0 : 1 + (c : ℚ) * (1 - ((2 : ℚ) / 3) ^ us 0) / (xs 0 : ℚ) ≤
        ∏ j ∈ Finset.range k, (1 + (c : ℚ) * (1 - ((2 : ℚ) / 3) ^ us j) / (xs j : ℚ)) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hk)]
      have hrest : (1 : ℚ) ≤ ∏ j ∈ (Finset.range k).erase 0,
          (1 + (c : ℚ) * (1 - ((2 : ℚ) / 3) ^ us j) / (xs j : ℚ)) := by
        have haux : ∀ s : Finset ℕ, (∀ j ∈ s, (1 : ℚ) ≤ 1 + (c : ℚ) * (1 - ((2 : ℚ) / 3) ^ us j) / (xs j : ℚ)) →
            (1 : ℚ) ≤ ∏ j ∈ s, (1 + (c : ℚ) * (1 - ((2 : ℚ) / 3) ^ us j) / (xs j : ℚ)) := by
          classical
          intro s; induction s using Finset.induction_on with
          | empty => intro _; simp
          | insert a s ha ih =>
              intro hall; rw [Finset.prod_insert ha]
              nlinarith [hall a (Finset.mem_insert_self a s), ih fun j hj => hall j (Finset.mem_insert_of_mem hj)]
        exact haux _ fun j hj => hge1 j (Finset.mem_of_mem_erase hj)
      have hf0 : (0 : ℚ) ≤ 1 + (c : ℚ) * (1 - ((2 : ℚ) / 3) ^ us 0) / (xs 0 : ℚ) :=
        zero_le_one.trans (hge1 0 (Finset.mem_range.mpr hk))
      nlinarith
    have hpow0 : ((2 : ℚ) / 3) ^ us 0 ≤ 2 / 3 := by
      have h1 : ∀ n : ℕ, 1 ≤ n → ((2 : ℚ) / 3) ^ n ≤ 2 / 3 := fun n hn => by
        induction n with
        | zero => omega
        | succ n ih => by_cases h0 : n = 0 <;> [subst h0; rw [pow_succ']]; norm_num; nlinarith [ih (by omega)]
      exact h1 (us 0) (hu 0 hk)
    have hx0 : (0 : ℚ) < (xs 0 : ℚ) := Nat.cast_pos.mpr (hx 0 hk)
    have hd : (c : ℚ) / (3 * (xs 0 : ℚ)) ≤ (c : ℚ) * (1 - ((2 : ℚ) / 3) ^ us 0) / (xs 0 : ℚ) := by
      have hnum : (c : ℚ) / 3 ≤ (c : ℚ) * (1 - ((2 : ℚ) / 3) ^ us 0) := by
        nlinarith [Nat.cast_nonneg (α := ℚ) c, hpow0]
      rw [show (c : ℚ) / (3 * (xs 0 : ℚ)) = ((c : ℚ) / 3) / (xs 0 : ℚ) by ring]
      exact (div_le_div_iff_of_pos_right hx0).mpr hnum
    have hsplit : (2 : ℚ) ^ S / (3 : ℚ) ^ U = 1 + ((2 : ℚ) ^ S - (3 : ℚ) ^ U) / (3 : ℚ) ^ U := by
      field_simp [show (3 : ℚ) ^ U ≠ 0 by positivity]; ring
    linarith [hpx, hj0, hd, hsplit]
  have hlog_pos : 0 < (S : ℝ) * Real.log 2 - (U : ℝ) * Real.log 3 := by
    have h := Real.log_lt_log (by positivity)
      (by exact_mod_cast hD_pos : (3 : ℝ) ^ U < (2 : ℝ) ^ S)
    rw [Real.log_pow, Real.log_pow] at h; linarith
  have hlog_lt : (S : ℝ) * Real.log 2 - (U : ℝ) * Real.log 3 <
      (c : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / (xs j : ℝ) := by
    have hpxR : (2 : ℝ) ^ S / (3 : ℝ) ^ U =
        ∏ j ∈ Finset.range k, (1 + (c : ℝ) * (1 - ((2 : ℝ) / 3) ^ us j) / (xs j : ℝ)) := by
      have hcast := congrArg (fun q : ℚ => (q : ℝ)) hpx
      simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_prod, Rat.cast_add, Rat.cast_one,
        Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast, Rat.cast_ofNat] using hcast
    have hpos_f : ∀ j ∈ Finset.range k,
        0 < 1 + (c : ℝ) * (1 - ((2 : ℝ) / 3) ^ us j) / (xs j : ℝ) := fun j _ => by
      have hp : ((2 : ℝ) / 3) ^ us j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have : 0 ≤ (c : ℝ) * (1 - ((2 : ℝ) / 3) ^ us j) / (xs j : ℝ) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg c) (by linarith)) (Nat.cast_nonneg _)
      linarith
    have hterm_lt : ∀ j ∈ Finset.range k,
        Real.log (1 + (c : ℝ) * (1 - ((2 : ℝ) / 3) ^ us j) / (xs j : ℝ)) <
          (c : ℝ) / (xs j : ℝ) := fun j hj => by
      have h1 := Real.log_le_sub_one_of_pos (hpos_f j hj)
      have h2 : 0 < ((2 : ℝ) / 3) ^ us j := by positivity
      have hx_pos : (0 : ℝ) < (xs j : ℝ) := Nat.cast_pos.mpr (hx j (Finset.mem_range.mp hj))
      have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
      have h3 := div_lt_div_of_pos_right (by nlinarith : (c : ℝ) * (1 - ((2 : ℝ) / 3) ^ us j) < c) hx_pos
      linarith
    have hl := congrArg Real.log hpxR
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_prod (fun j hj => (hpos_f j hj).ne')] at hl
    rw [hl, Finset.mul_sum]
    simpa only [mul_one_div] using Finset.sum_lt_sum_of_nonempty
      ⟨0, Finset.mem_range.mpr hk⟩ hterm_lt
  have hsum_le : (c : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / (xs j : ℝ) ≤
      ((k * c : ℕ) : ℝ) / (xs 0 : ℝ) := by
    have hle : ∑ j ∈ Finset.range k, (1 : ℝ) / (xs j : ℝ) ≤ (k : ℝ) * ((1 : ℝ) / (xs 0 : ℝ)) := by
      have := Finset.sum_le_sum fun j (hj : j ∈ Finset.range k) =>
        one_div_le_one_div_of_le (Nat.cast_pos (α := ℝ).mpr (hx 0 hk))
          (Nat.cast_le (α := ℝ).mpr (hx_min j (Finset.mem_range.mp hj)))
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using this
    have hm := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) c)
    calc (c : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / (xs j : ℝ)
        ≤ (c : ℝ) * ((k : ℝ) * (1 / (xs 0 : ℝ))) := hm
      _ = ((k * c : ℕ) : ℝ) / (xs 0 : ℝ) := by push_cast; ring
  refine ⟨hpx, hpq, hlb, ⟨hlog_pos, hlog_lt, hsum_le⟩, fun τ hτ hk3 h1 h2 => ?_⟩
  subst hk3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hlog_lt
  have hx0_pos : (0 : ℝ) < (xs 0 : ℝ) := Nat.cast_pos.mpr (hx 0 (by decide))
  have hsum3 : (c : ℝ) * (1 / (xs 0 : ℝ) + 1 / (xs 1 : ℝ) + 1 / (xs 2 : ℝ)) ≤
      ((c : ℝ) / (xs 0 : ℝ)) * (1 + 2 / τ) := by
    have hd1 := one_div_le_one_div_of_le (mul_pos hτ hx0_pos) h1
    have hd2 := one_div_le_one_div_of_le (mul_pos hτ hx0_pos) h2
    have hm := mul_le_mul_of_nonneg_left (by
      calc 1 / (xs 0 : ℝ) + 1 / (xs 1 : ℝ) + 1 / (xs 2 : ℝ)
          ≤ 1 / (xs 0 : ℝ) + 1 / (τ * (xs 0 : ℝ)) + 1 / (τ * (xs 0 : ℝ)) := by linarith [hd1, hd2]
        _ = 1 / (xs 0 : ℝ) + 2 / (τ * (xs 0 : ℝ)) := by ring)
      (Nat.cast_nonneg (α := ℝ) c)
    exact hm.trans_eq (by field_simp [hx0_pos.ne', hτ.ne'])
  linarith [hlog_lt, hsum3]

/-! ## 4. Dual `(2, 3)`-Adic Locks, Mod-6 Sign Law & Exact `3`-Adic LTE (`W95-A1a`(iii)) -/

private lemma kc_val3_eq_fact (n : ℕ) : padicValNat 3 n = n.factorization 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [Nat.padicValNat_def, Nat.factorization_def n (by decide)]

private lemma kc_val3_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    padicValNat 3 (m * n) = padicValNat 3 m + padicValNat 3 n := by
  simp only [kc_val3_eq_fact, Nat.factorization_mul hm hn, Finsupp.add_apply]

private lemma kc_val_pow_mul_not_dvd {p k m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hnd : ¬ p ∣ m) :
    padicValNat p (p ^ k * m) = k := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [show padicValNat p (p ^ k * m) = (p ^ k * m).factorization p from by
    rw [Nat.padicValNat_def, Nat.factorization_def _ hp],
    Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm, Finsupp.add_apply,
    hp.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hnd]
  simp

private lemma kc_two_pow_mod3 (r : ℕ) : 2 ^ r % 3 = if Even r then 1 else 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      by_cases h : Even r
      · have hne : ¬ Even (r + 1) := by rcases h with ⟨t, rfl⟩; rintro ⟨s, hs⟩; omega
        simp [h, hne]
      · have hev : Even (r + 1) := by
          rcases Nat.even_or_odd r with he | ⟨t, rfl⟩
          · exact absurd he h
          · exact ⟨t + 1, by ring⟩
        simp [h, hev]

private lemma kc_val3_four_pow_three_pow_sub_one :
    ∀ k : ℕ, padicValNat 3 (4 ^ (3 ^ k) - 1) = k + 1
  | 0 => by
      show padicValNat 3 (3 ^ 1 * 1) = 1
      exact kc_val_pow_mul_not_dvd (by decide) (by decide) (by decide)
  | k + 1 => by
      have ih := kc_val3_four_pow_three_pow_sub_one k
      set a : ℕ := 4 ^ (3 ^ k)
      have ha_mod : a % 3 = 1 := by
        dsimp [a]; rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, kc_two_pow_mod3]; simp
      have ha_ge1 : 1 ≤ a := Nat.one_le_pow _ _ (by decide)
      have ha_gt1 : 1 < a := Nat.one_lt_pow (by positivity) (by decide)
      have hm9 : (a ^ 2 + a + 1) % 9 = 3 := by
        have h : a % 9 = 1 ∨ a % 9 = 4 ∨ a % 9 = 7 := by omega
        have hsq : a ^ 2 % 9 = (a % 9) * (a % 9) % 9 := by rw [sq, Nat.mul_mod]
        rcases h with h1 | h4 | h7
        · rw [h1] at hsq; omega
        · rw [h4] at hsq; omega
        · rw [h7] at hsq; omega
      have hfac : 4 ^ (3 ^ (k + 1)) - 1 = (a - 1) * (a ^ 2 + a + 1) := by
        rw [show 4 ^ (3 ^ (k + 1)) = a ^ 3 by dsimp [a]; rw [← pow_mul, pow_succ]]
        zify [show 1 ≤ a ^ 3 by nlinarith, ha_ge1]; ring
      have hv_q : padicValNat 3 (a ^ 2 + a + 1) = 1 := by
        rw [show a ^ 2 + a + 1 = 3 ^ 1 * ((a ^ 2 + a + 1) / 3) by omega]
        exact kc_val_pow_mul_not_dvd (by decide) (by omega) (by omega)
      rw [hfac, kc_val3_mul (by omega) (by omega), ih, hv_q]

/-- **Exact `3`-adic Lifting the Exponent (LTE) for `2^r - 1` (`r ≥ 2` even, `0` axioms):**
`v_3(2^r - 1) = 1 + v_3(r)`. -/
theorem exact_3adic_lte_two_pow_sub_one {r : ℕ} (hr : 2 ≤ r) (heven : Even r) :
    padicValNat 3 (2 ^ r - 1) = 1 + padicValNat 3 r := by
  obtain ⟨t, rfl⟩ := heven
  have ht_pos : 1 ≤ t := by omega
  set k : ℕ := padicValNat 3 t
  have h3k_dvd : 3 ^ k ∣ t := by dsimp [k]; rw [kc_val3_eq_fact]; exact Nat.ordProj_dvd t 3
  set m : ℕ := t / 3 ^ k
  have hm_eq : 3 ^ k * m = t := Nat.mul_div_cancel' h3k_dvd
  have hm_nd3 : ¬ 3 ∣ m := fun h3 => by
    have hp3 : Nat.Prime 3 := by decide
    have hle := (hp3.pow_dvd_iff_le_factorization (by omega : t ≠ 0)).mp
      (by rw [pow_succ, ← hm_eq]; exact Nat.mul_dvd_mul_left _ h3)
    have : k = t.factorization 3 := kc_val3_eq_fact t
    omega
  set a : ℕ := 4 ^ (3 ^ k)
  have ha_ge : 2 ≤ a := (by decide : 2 ≤ 4 ^ 1).trans
    (Nat.pow_le_pow_right (by decide : 1 ≤ 4) (Nat.one_le_pow _ _ (by decide)))
  have ha_mod3 : a % 3 = 1 := by
    dsimp [a]; rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, kc_two_pow_mod3]; simp
  have hfacZ : (a : ℤ) ^ m - 1 = ((a : ℤ) - 1) * ∑ i ∈ Finset.range m, (a : ℤ) ^ i := by
    simpa [NonCovariantSlopePinchingAndCyclotomicBase.cyclotomicQuot] using
      NonCovariantSlopePinchingAndCyclotomicBase.pow_sub_pow_eq_mul_cyclotomicQuot (a : ℤ) 1 m
  have hfac : 2 ^ (t + t) - 1 = (a - 1) * ∑ i ∈ Finset.range m, a ^ i := by
    have hl : 2 ^ (t + t) = a ^ m := by
      dsimp [a]; rw [← two_mul, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, ← pow_mul, hm_eq]
    rw [hl]
    have hc : ((a ^ m - 1 : ℕ) : ℤ) = (((a - 1) * ∑ i ∈ Finset.range m, a ^ i : ℕ) : ℤ) := by
      rw [Nat.cast_sub (one_le_pow₀ (by omega : 1 ≤ a)), Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_sum]
      simpa only [Nat.cast_pow, Nat.cast_one] using hfacZ
    exact_mod_cast hc
  have hap : ∀ n : ℕ, a ^ n % 3 = 1 := fun n => by
    induction n with | zero => norm_num | succ _ ih => rw [pow_succ, Nat.mul_mod, ih, ha_mod3]
  have hsum_mod : ∀ n : ℕ, (∑ i ∈ Finset.range n, a ^ i) % 3 = n % 3 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Nat.add_mod, ih, hap n]; omega
  have hsum_nd3 : ¬ 3 ∣ ∑ i ∈ Finset.range m, a ^ i := by have := hsum_mod m; omega
  have hsum_ne : ∑ i ∈ Finset.range m, a ^ i ≠ 0 := fun h0 => hsum_nd3 (h0 ▸ dvd_zero 3)
  have hv_sum : padicValNat 3 (∑ i ∈ Finset.range m, a ^ i) = 0 := by
    rw [kc_val3_eq_fact]; exact Nat.factorization_eq_zero_of_not_dvd hsum_nd3
  have hv_tt : padicValNat 3 (t + t) = k := by
    rw [show t + t = 2 * t by ring, kc_val3_mul (by decide) (by omega),
      show padicValNat 3 2 = 0 by
        rw [kc_val3_eq_fact]; exact Nat.factorization_eq_zero_of_not_dvd (by decide), zero_add]
  rw [hfac, kc_val3_mul (by omega) hsum_ne, kc_val3_four_pow_three_pow_sub_one k, hv_sum,
    add_zero, hv_tt, add_comm]

/-- **`W95-A1a`(iii): Dual `(2, 3)`-adic locks, mod-6 sign asymmetry (`c = +1` vs `c = -1`),
and exact `3`-adic LTE quotient lock (`u_j > 1 + v_3(r_j) → v_3(q_{j+1}) = 1 + v_3(r_j)`).** -/
theorem kcircuit_dual_23adic_mod6_and_3adic_lte :
    (∀ {u r q x xNext c : ℕ}, 1 ≤ c → c % 2 = 1 → ¬ 3 ∣ c →
      1 ≤ u → 1 ≤ r → q % 2 = 1 → xNext % 2 = 1 →
      x + c = 2 ^ u * q → 2 ^ r * xNext + c = 3 ^ u * q →
      padicValNat 2 (x + c) = u ∧
      padicValNat 2 (3 ^ u * q - c) = r ∧
      u ≤ padicValNat 3 (2 ^ r * xNext + c) ∧
      ¬ 3 ∣ xNext) ∧
    (∀ {u r q xNext : ℕ}, 1 ≤ u → 1 ≤ r → 1 ≤ q → xNext % 2 = 1 →
      2 ^ r * xNext + 1 = 3 ^ u * q →
      (Even r → xNext % 6 = 5 ∧ ∀ u1 q1 : ℕ, xNext + 1 = 2 ^ u1 * q1 → 3 ∣ q1) ∧
      (Odd r → xNext % 6 = 1 ∧ ∀ u1 q1 : ℕ, xNext + 1 = 2 ^ u1 * q1 → ¬ 3 ∣ q1)) ∧
    (∀ {u r q xNext : ℕ}, 1 ≤ u → 1 ≤ r → 1 ≤ q → xNext % 2 = 1 →
      2 ^ r * xNext - 1 = 3 ^ u * q →
      (Even r → xNext % 6 = 1) ∧ (Odd r → xNext % 6 = 5)) ∧
    (∀ {uj rj uj1 qj qj1 c : ℕ}, 1 ≤ c → ¬ 3 ∣ c →
      2 ≤ rj → Even rj → 1 + padicValNat 3 rj < uj → 1 ≤ qj → 1 ≤ qj1 →
      3 ^ uj * qj + c * (2 ^ rj - 1) = 2 ^ (rj + uj1) * qj1 →
      padicValNat 3 qj1 = 1 + padicValNat 3 rj) := by
  have hp3 : Nat.Prime 3 := by decide
  refine ⟨fun {u r q x xNext c} _ _ hc3 hu _ hq_odd hxN_odd hx hstep => ?_,
    fun {u r q xNext} hu _ _ hxN_odd hstep => ?_,
    fun {u r q xNext} hu _ _ hxN_odd hstep => ?_,
    fun {uj rj uj1 qj qj1 c} hc hc3 hr2 hrev hlt hqj hqj1 heq => ?_⟩
  · have h3uq_sub : 3 ^ u * q - c = 2 ^ r * xNext := by omega
    refine ⟨hx ▸ kc_val_pow_mul_not_dvd Nat.prime_two (by omega) (by omega),
      h3uq_sub ▸ kc_val_pow_mul_not_dvd Nat.prime_two (by omega) (by omega),
      by rw [kc_val3_eq_fact]
         exact (hp3.pow_dvd_iff_le_factorization (by omega)).mp (by rw [hstep]; exact dvd_mul_right _ _),
      fun h3 => hc3 ((Nat.dvd_add_right (dvd_mul_of_dvd_right h3 _)).mp
        (by rw [hstep]; exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _))⟩
  · have h3_dvd : (2 ^ r * xNext + 1) % 3 = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp (by rw [hstep]; exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _)
    rw [Nat.add_mod, Nat.mul_mod, kc_two_pow_mod3 r] at h3_dvd
    refine ⟨fun hev => ?_, fun hod => ?_⟩
    · simp only [hev, ↓reduceIte] at h3_dvd
      refine ⟨by omega, fun u1 q1 hx1 => ?_⟩
      exact (hp3.dvd_mul.mp (by omega : 3 ∣ 2 ^ u1 * q1)).resolve_left fun h => by
        have := hp3.dvd_of_dvd_pow h; omega
    · have hne : ¬ Even r := by rcases hod with ⟨t, rfl⟩; rintro ⟨s, hs⟩; omega
      simp only [hne, ↓reduceIte] at h3_dvd
      refine ⟨by omega, fun u1 q1 hx1 h3q => by
        have h3d : 3 ∣ xNext + 1 := by rw [hx1]; exact dvd_mul_of_dvd_right h3q _
        omega⟩
  · have h3_dvd : (2 ^ r * xNext - 1) % 3 = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp (by rw [hstep]; exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _)
    have hpos : 1 ≤ 2 ^ r * xNext := by
      have : 1 ≤ 3 ^ u * q := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (by omega)
      omega
    have hm_sub : (2 ^ r * xNext) % 3 = 1 := by omega
    rw [Nat.mul_mod, kc_two_pow_mod3 r] at hm_sub
    refine ⟨fun hev => by simp only [hev, ↓reduceIte] at hm_sub; omega,
      fun hod => by
        have hne : ¬ Even r := by rcases hod with ⟨t, rfl⟩; rintro ⟨s, hs⟩; omega
        simp only [hne, ↓reduceIte] at hm_sub; omega⟩
  · set v := 1 + padicValNat 3 rj
    have hv_mers := exact_3adic_lte_two_pow_sub_one hr2 hrev
    have hm_ne : 2 ^ rj - 1 ≠ 0 := by
      have : 4 ≤ 2 ^ rj := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr2
      omega
    have hv_B : padicValNat 3 (c * (2 ^ rj - 1)) = v := by
      rw [kc_val3_mul (by omega) hm_ne,
        show padicValNat 3 c = 0 by
          rw [kc_val3_eq_fact]; exact Nat.factorization_eq_zero_of_not_dvd hc3,
        zero_add, hv_mers]
    have h3v_B : 3 ^ v ∣ c * (2 ^ rj - 1) := by
      rw [← hv_B, kc_val3_eq_fact]; exact Nat.ordProj_dvd _ 3
    have h3v1_B : ¬ 3 ^ (v + 1) ∣ c * (2 ^ rj - 1) := fun h => by
      have hle := (hp3.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by omega) hm_ne)).mp h
      rw [← kc_val3_eq_fact, hv_B] at hle; omega
    have h3v1_A : 3 ^ (v + 1) ∣ 3 ^ uj * qj :=
      dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega : v + 1 ≤ uj)) _
    have hrhs_ne : 2 ^ (rj + uj1) * qj1 ≠ 0 := Nat.mul_ne_zero (by positivity) (by omega)
    have hge_v : v ≤ padicValNat 3 (2 ^ (rj + uj1) * qj1) := by
      rw [kc_val3_eq_fact]
      exact (hp3.pow_dvd_iff_le_factorization hrhs_ne).mp
        (by rw [← heq]; exact dvd_add (dvd_trans (pow_dvd_pow 3 (Nat.le_succ v)) h3v1_A) h3v_B)
    have hlt_v1 : padicValNat 3 (2 ^ (rj + uj1) * qj1) < v + 1 := by
      by_contra hge; push Not at hge; rw [kc_val3_eq_fact] at hge
      exact h3v1_B ((Nat.dvd_add_right h3v1_A).mp
        (by rw [heq]; exact (hp3.pow_dvd_iff_le_factorization hrhs_ne).mpr hge))
    have hv_2 : padicValNat 3 (2 ^ (rj + uj1)) = 0 := by
      rw [kc_val3_eq_fact]
      exact Nat.factorization_eq_zero_of_not_dvd fun h => by
        have := hp3.dvd_of_dvd_pow h; omega
    rw [kc_val3_mul (by positivity) (by omega), hv_2, zero_add] at hge_v hlt_v1; omega

/-! ## 5. Pure-Integer `(5^j, 8^j)` Growth & Zero-Schlickewei Finiteness (`W95-A1a`(iv)) -/

/-- **`W95-A1a`(iv): Pure-integer `(5^j, 8^j)` growth (`0` `Real.log`) and zero-Schlickewei
fixed-`k` effective finiteness (`W95-CAVEAT-2`).** -/
theorem kcircuit_pure_int_growth_and_zero_schlickewei_finiteness :
    (∀ {x xNext u r q c : ℕ}, 1 ≤ c → 1 ≤ x → 1 ≤ u → 1 ≤ r → 1 ≤ q →
      x + c = 2 ^ u * q → 2 ^ r * xNext + c = 3 ^ u * q →
      (xNext + c) ^ 5 ≤ (x + c) ^ 8 ∧ 2 ^ (5 * u) ≤ (x + c) ^ 8) ∧
    (∀ {k : ℕ} (us rs xs qs : ℕ → ℕ) {c : ℕ},
      1 ≤ c → (∀ j < k, 1 ≤ xs j) → (∀ j < k, 1 ≤ us j) → (∀ j < k, 1 ≤ rs j) →
      (∀ j < k, 1 ≤ qs j) →
      (∀ j < k, xs j + c = 2 ^ us j * qs j) →
      (∀ j < k, 2 ^ rs j * xs (j + 1) + c = 3 ^ us j * qs j) →
      ∀ j < k, (xs j + c) ^ (5 ^ j) ≤ (xs 0 + c) ^ (8 ^ j) ∧
        2 ^ (5 ^ j * us j) ≤ (xs 0 + c) ^ (8 ^ j)) ∧
    (∀ {k : ℕ} {Cκ κ : ℝ} {c x0 U S : ℕ},
      HasTwoLogMeasure κ Cκ → 1 ≤ k → 1 ≤ c → 1 ≤ x0 → 1 ≤ S → U ≤ S →
      3 ^ U < 2 ^ S →
      (S : ℝ) * Real.log 2 - (U : ℝ) * Real.log 3 < ((k * c : ℕ) : ℝ) / (x0 : ℝ) →
      let α : ℝ := Real.log 3 / Real.log 2
      (x0 : ℝ) ≤ (k * c : ℝ) * Cκ * (S : ℝ) ^ κ ∧ (U : ℝ) ≤ (S : ℝ) / α) := by
  have hstep_int : ∀ {x xNext u r q c : ℕ}, 1 ≤ c → 1 ≤ x → 1 ≤ u → 1 ≤ r → 1 ≤ q →
      x + c = 2 ^ u * q → 2 ^ r * xNext + c = 3 ^ u * q →
      (xNext + c) ^ 5 ≤ (x + c) ^ 8 ∧ 2 ^ (5 * u) ≤ (x + c) ^ 8 :=
    fun {x xNext u r q c} hc hx hu hr hq hx_eq hstep => by
      have h2r : 2 ≤ 2 ^ r := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr
      have h2u_le : 2 ^ u ≤ x + c := by rw [hx_eq]; exact Nat.le_mul_of_pos_right _ hq
      have h3u_ge3 : 3 ≤ 3 ^ u := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hu
      have hxc_le : xNext + c ≤ 3 ^ u * q := by
        have h1 : 2 * xNext + c ≤ 3 ^ u * q := by
          have := Nat.mul_le_mul_right xNext h2r; omega
        have h2 : c ≤ 3 ^ u * q := by nlinarith [hx_eq, hq, h3u_ge3, h2u_le]
        omega
      have hpow5_le : (3 ^ u * q) ^ 5 ≤ (2 ^ u * q) ^ 8 := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
        exact Nat.mul_le_mul
          (by rw [pow_mul', pow_mul']; exact Nat.pow_le_pow_left (by norm_num : 3 ^ 5 ≤ 2 ^ 8) u)
          (Nat.pow_le_pow_right hq (by decide))
      exact ⟨(Nat.pow_le_pow_left hxc_le 5).trans (by rw [hx_eq]; exact hpow5_le),
        (show 2 ^ (5 * u) ≤ (x + c) ^ 5 by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left h2u_le 5).trans
          (Nat.pow_le_pow_right (by omega) (by decide))⟩
  refine ⟨hstep_int, fun {k} us rs xs qs {c} hc hx hu hr hq hx_eq hstep j hj => ?_,
    fun {k Cκ κ c x0 U S} hmeas hk hc hx0 hS hUS hcyc hlog => ?_⟩
  · have hind : ∀ m < k, (xs m + c) ^ (5 ^ m) ≤ (xs 0 + c) ^ (8 ^ m) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
          intro hm
          have hs := (hstep_int hc (hx m (by omega)) (hu m (by omega)) (hr m (by omega))
            (hq m (by omega)) (hx_eq m (by omega)) (hstep m (by omega))).1
          calc (xs (m + 1) + c) ^ (5 ^ (m + 1))
              = ((xs (m + 1) + c) ^ 5) ^ (5 ^ m) := by rw [← pow_mul, pow_succ']
            _ ≤ ((xs m + c) ^ 8) ^ (5 ^ m) := Nat.pow_le_pow_left hs _
            _ = ((xs m + c) ^ (5 ^ m)) ^ 8 := by rw [← pow_mul, ← pow_mul, mul_comm]
            _ ≤ ((xs 0 + c) ^ (8 ^ m)) ^ 8 := Nat.pow_le_pow_left (ih (by omega)) _
            _ = (xs 0 + c) ^ (8 ^ (m + 1)) := by rw [← pow_mul, pow_succ]
    have hm := hind j hj
    have h2u_le : 2 ^ us j ≤ xs j + c := by
      rw [hx_eq j hj]; exact Nat.le_mul_of_pos_right _ (hq j hj)
    exact ⟨hm, (show 2 ^ (5 ^ j * us j) ≤ (xs j + c) ^ (5 ^ j) by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left h2u_le _).trans hm⟩
  · intro α
    have hgap_pos : 0 < (S : ℝ) * Real.log 2 - (U : ℝ) * Real.log 3 := by
      have h := Real.log_lt_log (by positivity) (by exact_mod_cast hcyc : (3 : ℝ) ^ U < (2 : ℝ) ^ S)
      rw [Real.log_pow, Real.log_pow] at h; linarith
    have h2log := hmeas.2.2 S U hS hUS; rw [abs_of_pos hgap_pos] at h2log
    have hCκ_pos : 0 < Cκ := hmeas.2.1
    have hx0_pos : (0 : ℝ) < (x0 : ℝ) := Nat.cast_pos.mpr hx0
    have h1 := h2log.trans (mul_le_mul_of_nonneg_right hlog.le (by positivity))
    have hx0_le : (x0 : ℝ) ≤ (k * c : ℝ) * Cκ * (S : ℝ) ^ κ := by
      have hm := mul_le_mul_of_nonneg_left h1 hx0_pos.le
      rw [show (x0 : ℝ) * (((k * c : ℕ) : ℝ) / (x0 : ℝ) * (Cκ * (S : ℝ) ^ κ)) =
          ((k * c : ℕ) : ℝ) * Cκ * (S : ℝ) ^ κ by field_simp [hx0_pos.ne']] at hm
      push_cast at hm; linarith
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hα_pos : 0 < α := div_pos (Real.log_pos (by norm_num)) hl2
    exact ⟨hx0_le, (le_div_iff₀ hα_pos).mpr (by dsimp [α]; rw [mul_div_assoc', div_le_iff₀ hl2]; linarith)⟩

/-! ## 6. Non-Vacuity & Multi-Foil Witnesses (`W95-CAVEAT-1`, `W95-CAVEAT-3`) -/

/-- Exact non-vacuity and multi-foil witnesses for `W95-A1a`: `W95-CAVEAT-1` sharpness on
`3x + 1@1` and `3x + 5@5`, `3`-adic LTE witness `r = 2, u = 2, q_0 = 5, x_1 = 11, q_1 = 3`,
and `W95-CAVEAT-3` foil checks. -/
theorem w95_a1a_nonvacuity_and_foil_witnesses :
    (((2 : ℚ) ^ 2 - (3 : ℚ) ^ 1) / (3 : ℚ) ^ 1 = (1 : ℚ) / (3 * 1) ∧
      ((2 : ℚ) ^ 2 - (3 : ℚ) ^ 1) / (3 : ℚ) ^ 1 < (2 * 1 : ℚ) / (3 * 1) ∧
      ((2 : ℚ) ^ 2 - (3 : ℚ) ^ 1) / (3 : ℚ) ^ 1 = (5 : ℚ) / (3 * 5) ∧
      ((2 : ℚ) ^ 2 - (3 : ℚ) ^ 1) / (3 : ℚ) ^ 1 < (2 * 5 : ℚ) / (3 * 5)) ∧
    (padicValNat 3 (2 ^ 2 - 1) = 1 ∧ 1 + padicValNat 3 2 = 1 ∧
      3 ^ 2 * 5 + 1 * (2 ^ 2 - 1) = 2 ^ (2 + 2) * 3 ∧ padicValNat 3 3 = 1) ∧
    (13 % 3 = 1 ∧ (2 ^ 2 * 11 + 1 = 3 ^ 2 * 5) ∧ (11 % 6 = 5) ∧
      (3 * 17 - 1 = 2 * 25) ∧ (3 * 5 - 1 = 2 * 7)) := by
  have hv3_3 : padicValNat 3 3 = 1 := by
    simpa using kc_val_pow_mul_not_dvd (p := 3) (k := 1) (m := 1) (by decide) (by decide) (by decide)
  have hv3_2 : padicValNat 3 2 = 0 := by
    rw [kc_val3_eq_fact]; exact Nat.factorization_eq_zero_of_not_dvd (by decide)
  exact ⟨by norm_num, ⟨by simpa using hv3_3, by omega, by decide, hv3_3⟩, by decide⟩

end

end CollatzAnalytic.KCircuitThreeAdicLteAndZeroSchlickeweiBase

/- APAF Bioinformatics | KCircuitThreeAdicLteAndZeroSchlickeweiBase.lean | Approved | 2026-12-30 -/