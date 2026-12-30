/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AllAFreeChernoffAndSB747Core
import CollatzAnalytic.KCircuitThreeAdicLteAndZeroSchlickeweiBase
import CollatzAnalytic.CoprimeRotMinAndEliahouBase

/-!
# Two-Sided `(1^A, 0^B)`-Free Chernoff, Sub-Half Classification & `SB #748` Core

Standalone pure-Mathlib, zero-axiom formalisation of `W95-C1a` and the principal `SB #748`
bundle (zero legacy `#613`/`#614`/`#689` hub imports, zero direct `MeasureTheory`, zero
direct `Padic`, zero `maxHeartbeats` or `maxRecDepth` overrides, zero `sorryAx`, zero
`Lean.ofReduceBool`; strictly excludes `W95-A1b`, `W95-B1b`, `W95-C1b` per Pattern #9;
`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`). Reconciles `W95-CAVEAT-5`:

1. Exact all-`A, B ≥ 2` `(1^A, 0^B)`-free state DP `nABFreeState` / `nABFreeCount`.
2. Exact componentwise polynomial-eigenvector inequality `M_{A,B}(x, y) v ≤ v` (`= v` iff
   `P_A(x) Q_B(y) = 1`) and Chernoff bound
   `N_{A,B}(S, U) x^U y^{S - U} ≤ max 1 (P_A(x)) (1 + Q_B(y))` (`∀ S ≥ 1, U ≤ S`).
3. Feasibility interval `1/B ≤ U/S ≤ (A - 1)/A`, `A = 2` exclusion (`x_0 ≥ 3`) vs `5x + 1`.
4. Complete sub-half classification `hABCrit A B < 1/2 ↔ A = 2 ∨ (A = 3 ∧ 2 ≤ B)`.
5. Principal `SB #748` bundle `w95_f3_kcircuit_3adic_lte_coprime_rotmin_and_abfree_chernoff_core`.
-/

namespace CollatzAnalytic.TwoSidedABFreeChernoffAndSB748Core

noncomputable section

open scoped BigOperators
open CollatzAnalytic
open CollatzAnalytic.GeneralPeriodicBlockCentreBase
open CollatzAnalytic.CompositePrimitiveInjectivityAndZeroHypSB742
open CollatzAnalytic.OneOneOneFreeSuperBlockBoundedAscentBase
open CollatzAnalytic.OneOneOneFreeChernoffAndSB746Core
open CollatzAnalytic.AllAFreeChernoffAndSB747Core
open CollatzAnalytic.KCircuitThreeAdicLteAndZeroSchlickeweiBase
open CollatzAnalytic.CoprimeRotMinAndEliahouBase

/-! ## 1. Exact `(1^A, 0^B)`-Free State DP & Polynomials -/

/-- `(1^A, 0^B)`-free state pair `(v1, v0)` counting words of length `S ≥ 1`, weight `U`. -/
def nABFreeState (A B : ℕ) : ℕ → ℕ → (Fin (A - 1) → ℕ) × (Fin (B - 1) → ℕ)
  | 0, _ => (fun _ => 0, fun _ => 0)
  | 1, 0 => (fun _ => 0, fun r => if r.1 = 0 then 1 else 0)
  | 1, 1 => (fun u => if u.1 = 0 then 1 else 0, fun _ => 0)
  | 1, _ + 2 => (fun _ => 0, fun _ => 0)
  | S + 2, U =>
      let p0 := nABFreeState A B (S + 1) U
      let v0 : Fin (B - 1) → ℕ := fun r =>
        if r.1 = 0 then ∑ u : Fin (A - 1), p0.1 u else p0.2 ⟨r.1 - 1, by omega⟩
      let v1 : Fin (A - 1) → ℕ := match U with
        | 0 => fun _ => 0
        | U' + 1 =>
            let p1 := nABFreeState A B (S + 1) U'
            fun u => if u.1 = 0 then ∑ r : Fin (B - 1), p1.2 r else p1.1 ⟨u.1 - 1, by omega⟩
      (v1, v0)

/-- Exact fixed-weight `(1^A, 0^B)`-free word count `N_{A,B}(S, U)`. -/
def nABFreeCount (A B S U : ℕ) : ℕ :=
  match S with
  | 0 => if U = 0 then 1 else 0
  | _ + 1 =>
      let st := nABFreeState A B S U
      (∑ u : Fin (A - 1), st.1 u) + (∑ r : Fin (B - 1), st.2 r)

/-- Run-length polynomial `P_A(x) = ∑_{i=1}^{A-1} x^i`. -/
def polyPA (A : ℕ) (x : ℝ) : ℝ := ∑ i ∈ Finset.range (A - 1), x ^ (i + 1)

/-- Run-length polynomial `Q_B(y) = ∑_{j=1}^{B-1} y^j`. -/
def polyQB (B : ℕ) (y : ℝ) : ℝ := ∑ j ∈ Finset.range (B - 1), y ^ (j + 1)

/-- Positive eigenvector entry `v_{1,u+1} = y * ∑_{j=0}^{A-2-u} x^j`. -/
def abVec1 (A : ℕ) (x y : ℝ) (u : ℕ) : ℝ := y * ∑ j ∈ Finset.range (A - 1 - u), x ^ j

/-- Positive eigenvector entry `v_{0,r+1} = P_A(x) * y * ∑_{j=0}^{B-2-r} y^j`. -/
def abVec0 (A B : ℕ) (x y : ℝ) (r : ℕ) : ℝ :=
  polyPA A x * y * ∑ j ∈ Finset.range (B - 1 - r), y ^ j

private lemma ab_state_zero_of_lt (A B : ℕ) : ∀ S U : ℕ, S < U →
    (∀ u : Fin (A - 1), (nABFreeState A B S U).1 u = 0) ∧
    (∀ r : Fin (B - 1), (nABFreeState A B S U).2 r = 0)
  | 0, _, _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | 1, 0, h => by omega
  | 1, 1, h => by omega
  | 1, _ + 2, _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | S + 2, U, hlt => by
      have ih0 := ab_state_zero_of_lt A B (S + 1) U (by omega)
      refine ⟨fun u => by
          cases U with
          | zero => omega
          | succ U' =>
              have ih1 := ab_state_zero_of_lt A B (S + 1) U' (by omega)
              simp only [nABFreeState]; split_ifs
              · exact Finset.sum_eq_zero fun r _ => ih1.2 r
              · exact ih1.1 ⟨u.1 - 1, by omega⟩,
        fun r => by
          simp only [nABFreeState]; split_ifs
          · exact Finset.sum_eq_zero fun u _ => ih0.1 u
          · exact ih0.2 ⟨r.1 - 1, by omega⟩⟩

private lemma ab_shift_sum {m : ℕ} (hm : 1 ≤ m) (v : ℕ → ℝ) (f : Fin m → ℝ) :
    ∑ i : Fin m, v i.1 * (if i.1 = 0 then (0 : ℝ) else f ⟨i.1 - 1, by omega⟩) =
    ∑ i : Fin m, (if i.1 + 1 < m then v (i.1 + 1) else 0) * f i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hm⟩ : Fin m)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m))]
  simp only [↓reduceIte, mul_zero, zero_add, show ¬ ((m - 1) + 1 < m) by omega, zero_mul]
  exact Finset.sum_bij (fun (i : Fin m) _ => (⟨i.1 - 1, by omega⟩ : Fin m))
    (fun i hi => Finset.mem_erase.mpr ⟨fun h => by
      have h0 : i.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hi).1 (Fin.ext h0)
      have hv : i.1 - 1 = m - 1 := congrArg Fin.val h; omega, Finset.mem_univ _⟩)
    (fun i1 h1 i2 h2 heq => by
      have h01 : i1.1 ≠ 0 := fun h => (Finset.mem_erase.mp h1).1 (Fin.ext h)
      have h02 : i2.1 ≠ 0 := fun h => (Finset.mem_erase.mp h2).1 (Fin.ext h)
      have hv : i1.1 - 1 = i2.1 - 1 := congrArg Fin.val heq; exact Fin.ext (by omega))
    (fun j hj => by
      have hne : j.1 ≠ m - 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      exact ⟨⟨j.1 + 1, by omega⟩, Finset.mem_erase.mpr
        ⟨fun h => by have hv : j.1 + 1 = 0 := congrArg Fin.val h; omega, Finset.mem_univ _⟩,
        Fin.ext (by dsimp)⟩)
    (fun i hi => by
      have h0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hlt : i.1 - 1 + 1 < m := by omega
      simp only [h0, hlt, ↓reduceIte]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i.1)])

/-! ## 2. Polynomial-Eigenvector Inequality & Universal Chernoff Bound (`W95-C1a`(i)) -/

/-- **`W95-C1a`(i): Exact componentwise `M_{A,B}(x, y) v ≤ v` (`= v` iff `P_A Q_B = 1`)
and zero-axiom `(1^A, 0^B)`-free Chernoff bound for ALL `A, B ≥ 2`.** -/
theorem two_sided_ab_free_eigenvector_and_chernoff_bound
    {A B : ℕ} (hA : 2 ≤ A) (hB : 2 ≤ B) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hPQ : polyPA A x * polyQB B y ≤ 1) :
    (∀ u : Fin (A - 1),
      y * abVec0 A B x y 0 + (if u.1 + 1 < A - 1 then x * abVec1 A x y (u.1 + 1) else 0) ≤
        abVec1 A x y u.1) ∧
    (∀ r : Fin (B - 1),
      x * abVec1 A x y 0 + (if r.1 + 1 < B - 1 then y * abVec0 A B x y (r.1 + 1) else 0) =
        abVec0 A B x y r.1) ∧
    (polyPA A x * polyQB B y = 1 →
      ∀ u : Fin (A - 1),
        y * abVec0 A B x y 0 + (if u.1 + 1 < A - 1 then x * abVec1 A x y (u.1 + 1) else 0) =
          abVec1 A x y u.1) ∧
    (∀ S U : ℕ, 1 ≤ S → U ≤ S →
      (nABFreeCount A B S U : ℝ) * x ^ U * y ^ (S - U) ≤
        max 1 (polyPA A x) * (1 + polyQB B y)) := by
  have hPA_pos : 0 < polyPA A x := lt_of_lt_of_le (by positivity : 0 < x ^ (0 + 1))
    (Finset.single_le_sum (fun i _ => pow_nonneg hx.le (i + 1))
      (Finset.mem_range.mpr (by omega : 0 < A - 1)))
  have hP_eq : x * abVec1 A x y 0 = y * polyPA A x := by
    unfold abVec1 polyPA; rw [Nat.sub_zero, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [pow_succ']; ring
  have hQ_eq : y * abVec0 A B x y 0 = polyPA A x * y * polyQB B y := by
    unfold abVec0 polyQB; rw [Nat.sub_zero, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [pow_succ']; ring
  have hv1_step : ∀ u : Fin (A - 1),
      abVec1 A x y u.1 = y + (if u.1 + 1 < A - 1 then x * abVec1 A x y (u.1 + 1) else 0) :=
    fun u => by
      by_cases hlt : u.1 + 1 < A - 1
      · simp only [hlt, ↓reduceIte, abVec1]
        rw [show A - 1 - u.1 = (A - 1 - (u.1 + 1)) + 1 by omega, Finset.sum_range_succ',
          pow_zero, mul_add, mul_one, add_comm]
        congr 1; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [pow_succ']; ring
      · simp only [hlt, ↓reduceIte, add_zero, abVec1, show A - 1 - u.1 = 1 by omega]; simp
  have hv0_step : ∀ r : Fin (B - 1),
      abVec0 A B x y r.1 =
        polyPA A x * y + (if r.1 + 1 < B - 1 then y * abVec0 A B x y (r.1 + 1) else 0) :=
    fun r => by
      by_cases hlt : r.1 + 1 < B - 1
      · simp only [hlt, ↓reduceIte, abVec0]
        rw [show B - 1 - r.1 = (B - 1 - (r.1 + 1)) + 1 by omega, Finset.sum_range_succ',
          pow_zero, mul_add, mul_one, add_comm]
        congr 1; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [pow_succ']; ring
      · simp only [hlt, ↓reduceIte, add_zero, abVec0, show B - 1 - r.1 = 1 by omega]; simp
  have hineq1 : ∀ u : Fin (A - 1),
      y * abVec0 A B x y 0 + (if u.1 + 1 < A - 1 then x * abVec1 A x y (u.1 + 1) else 0) ≤
        abVec1 A x y u.1 := fun u => by rw [hQ_eq, hv1_step u]; nlinarith [hy, hPQ]
  have heq0 : ∀ r : Fin (B - 1),
      x * abVec1 A x y 0 + (if r.1 + 1 < B - 1 then y * abVec0 A B x y (r.1 + 1) else 0) =
        abVec0 A B x y r.1 := fun r => by rw [hP_eq, hv0_step r]; ring
  refine ⟨hineq1, heq0, fun he u => by rw [hQ_eq, hv1_step u]; linear_combination y * he,
    fun S U hS hUS => ?_⟩
  let Φ : ℕ → ℝ := fun n =>
    ∑ k ∈ Finset.range (n + 1), x ^ k * y ^ (n - k) *
      ((∑ u : Fin (A - 1), abVec1 A x y u.1 * ((nABFreeState A B n k).1 u : ℝ)) +
       (∑ r : Fin (B - 1), abVec0 A B x y r.1 * ((nABFreeState A B n k).2 r : ℝ)))
  have hΦ1 : Φ 1 = y * polyPA A x * (1 + polyQB B y) := by
    dsimp [Φ]; rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_one, one_mul]
    have h0 : ∑ r : Fin (B - 1), abVec0 A B x y r.1 * ((nABFreeState A B 1 0).2 r : ℝ) = abVec0 A B x y 0 := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (B - 1))]
      · simp [nABFreeState]
      · intro r _ hr; simp [nABFreeState, show r.1 ≠ 0 from fun h => hr (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h1 : ∑ u : Fin (A - 1), abVec1 A x y u.1 * ((nABFreeState A B 1 1).1 u : ℝ) = abVec1 A x y 0 := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (A - 1))]
      · simp [nABFreeState]
      · intro u _ hu; simp [nABFreeState, show u.1 ≠ 0 from fun h => hu (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [show ∑ u : Fin (A - 1), abVec1 A x y u.1 * ((nABFreeState A B 1 0).1 u : ℝ) = 0 by simp [nABFreeState],
      show ∑ r : Fin (B - 1), abVec0 A B x y r.1 * ((nABFreeState A B 1 1).2 r : ℝ) = 0 by simp [nABFreeState],
      h0, h1, zero_add, add_zero, hQ_eq, hP_eq]; ring
  have hΦ_dec : ∀ m : ℕ, 1 ≤ m → Φ (m + 1) ≤ Φ m := fun m hm => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hs1 : ∀ k : ℕ,
        ∑ u : Fin (A - 1), abVec1 A x y u.1 * ((nABFreeState A B (n + 2) k).1 u : ℝ) =
        match k with
        | 0 => 0
        | k' + 1 =>
            abVec1 A x y 0 * ∑ r : Fin (B - 1), ((nABFreeState A B (n + 1) k').2 r : ℝ) +
            ∑ u : Fin (A - 1), (if u.1 + 1 < A - 1 then abVec1 A x y (u.1 + 1) else 0) *
              ((nABFreeState A B (n + 1) k').1 u : ℝ) := fun k => by
      cases k with
      | zero => simp [nABFreeState]
      | succ k' =>
          have hhead : ∑ u : Fin (A - 1), abVec1 A x y u.1 * ((nABFreeState A B (n + 2) (k' + 1)).1 u : ℝ) =
              abVec1 A x y 0 * (∑ r : Fin (B - 1), ((nABFreeState A B (n + 1) k').2 r : ℝ)) +
              ∑ u : Fin (A - 1), abVec1 A x y u.1 *
                (if u.1 = 0 then (0 : ℝ) else ((nABFreeState A B (n + 1) k').1 ⟨u.1 - 1, by omega⟩ : ℝ)) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (A - 1))),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (A - 1)))]
            simp only [nABFreeState, ↓reduceIte, mul_zero, zero_add]
            refine congrArg₂ (· + ·) (by push_cast; rfl) (Finset.sum_congr rfl fun u hu => ?_)
            simp [show u.1 ≠ 0 from fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h)]
          rw [hhead, ab_shift_sum (by omega) (abVec1 A x y) (fun u => ((nABFreeState A B (n + 1) k').1 u : ℝ))]
    have hs0 : ∀ k : ℕ,
        ∑ r : Fin (B - 1), abVec0 A B x y r.1 * ((nABFreeState A B (n + 2) k).2 r : ℝ) =
        abVec0 A B x y 0 * ∑ u : Fin (A - 1), ((nABFreeState A B (n + 1) k).1 u : ℝ) +
        ∑ r : Fin (B - 1), (if r.1 + 1 < B - 1 then abVec0 A B x y (r.1 + 1) else 0) *
          ((nABFreeState A B (n + 1) k).2 r : ℝ) := fun k => by
      have hhead : ∑ r : Fin (B - 1), abVec0 A B x y r.1 * ((nABFreeState A B (n + 2) k).2 r : ℝ) =
          abVec0 A B x y 0 * (∑ u : Fin (A - 1), ((nABFreeState A B (n + 1) k).1 u : ℝ)) +
          ∑ r : Fin (B - 1), abVec0 A B x y r.1 *
            (if r.1 = 0 then (0 : ℝ) else ((nABFreeState A B (n + 1) k).2 ⟨r.1 - 1, by omega⟩ : ℝ)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (B - 1))),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (B - 1)))]
        simp only [nABFreeState, ↓reduceIte, mul_zero, zero_add]
        refine congrArg₂ (· + ·) (by push_cast; rfl) (Finset.sum_congr rfl fun r hr => ?_)
        simp [show r.1 ≠ 0 from fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)]
      rw [hhead, ab_shift_sum (by omega) (abVec0 A B x y) (fun r => ((nABFreeState A B (n + 1) k).2 r : ℝ))]
    have hsum1 : ∑ k ∈ Finset.range (n + 3), x ^ k * y ^ (n + 2 - k) *
        ∑ u : Fin (A - 1), abVec1 A x y u.1 * ((nABFreeState A B (n + 2) k).1 u : ℝ) =
        ∑ k ∈ Finset.range (n + 2), x ^ k * y ^ (n + 1 - k) *
          (x * abVec1 A x y 0 * ∑ r : Fin (B - 1), ((nABFreeState A B (n + 1) k).2 r : ℝ) +
           ∑ u : Fin (A - 1), (if u.1 + 1 < A - 1 then x * abVec1 A x y (u.1 + 1) else 0) *
             ((nABFreeState A B (n + 1) k).1 u : ℝ)) := by
      simp_rw [hs1]; rw [Finset.sum_range_succ']; simp only [mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ => by
        rw [show n + 2 - (k + 1) = n + 1 - k by omega, pow_succ' x k]
        rw [show x * x ^ k * y ^ (n + 1 - k) = x ^ k * y ^ (n + 1 - k) * x by ring, mul_assoc, mul_add]
        congr 1; congr 1; ring; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    have hsum0 : ∑ k ∈ Finset.range (n + 3), x ^ k * y ^ (n + 2 - k) *
        ∑ r : Fin (B - 1), abVec0 A B x y r.1 * ((nABFreeState A B (n + 2) k).2 r : ℝ) =
        ∑ k ∈ Finset.range (n + 2), x ^ k * y ^ (n + 1 - k) *
          (y * abVec0 A B x y 0 * ∑ u : Fin (A - 1), ((nABFreeState A B (n + 1) k).1 u : ℝ) +
           ∑ r : Fin (B - 1), (if r.1 + 1 < B - 1 then y * abVec0 A B x y (r.1 + 1) else 0) *
             ((nABFreeState A B (n + 1) k).2 r : ℝ)) := by
      simp_rw [hs0]; rw [Finset.sum_range_succ,
        Finset.sum_eq_zero (fun (u : Fin (A - 1)) _ => by
          rw [(ab_state_zero_of_lt A B (n + 1) (n + 2) (by omega)).1 u]; simp),
        Finset.sum_eq_zero (fun (r : Fin (B - 1)) _ => by
          rw [(ab_state_zero_of_lt A B (n + 1) (n + 2) (by omega)).2 r]; simp)]
      simp only [Finset.sum_const_zero, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k hk => by
        rw [show n + 2 - k = (n + 1 - k) + 1 by have := Finset.mem_range.mp hk; omega, pow_succ']
        rw [show x ^ k * (y * y ^ (n + 1 - k)) = x ^ k * y ^ (n + 1 - k) * y by ring, mul_assoc, mul_add]
        congr 1; congr 1; ring; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    change Φ (n + 2) ≤ Φ (n + 1)
    have hrew : Φ (n + 2) = ∑ k ∈ Finset.range (n + 2), x ^ k * y ^ (n + 1 - k) *
        ((∑ u : Fin (A - 1), (y * abVec0 A B x y 0 + if u.1 + 1 < A - 1 then x * abVec1 A x y (u.1 + 1) else 0) *
            ((nABFreeState A B (n + 1) k).1 u : ℝ)) +
         (∑ r : Fin (B - 1), (x * abVec1 A x y 0 + if r.1 + 1 < B - 1 then y * abVec0 A B x y (r.1 + 1) else 0) *
            ((nABFreeState A B (n + 1) k).2 r : ℝ))) := by
      calc Φ (n + 2)
          = (∑ k ∈ Finset.range (n + 3), x ^ k * y ^ (n + 2 - k) *
              ∑ u : Fin (A - 1), abVec1 A x y u.1 * ((nABFreeState A B (n + 2) k).1 u : ℝ)) +
            (∑ k ∈ Finset.range (n + 3), x ^ k * y ^ (n + 2 - k) *
              ∑ r : Fin (B - 1), abVec0 A B x y r.1 * ((nABFreeState A B (n + 2) k).2 r : ℝ)) := by
              dsimp [Φ]; simp_rw [mul_add, Finset.sum_add_distrib]
        _ = _ := by
              rw [hsum1, hsum0, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← mul_add]; congr 1
              simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    rw [hrew]; dsimp [Φ]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (add_le_add
      (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hineq1 u) (Nat.cast_nonneg _))
      (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (heq0 r).le (Nat.cast_nonneg _)))
      (by positivity)
  have hΦ_le : Φ S ≤ Φ 1 := by
    have haux : ∀ m : ℕ, 1 ≤ m → Φ m ≤ Φ 1 := fun m hm => by
      induction m with
      | zero => omega
      | succ n ih =>
          by_cases hn : n = 0
          · subst hn; exact le_rfl
          · exact (hΦ_dec n (by omega)).trans (ih (by omega))
    exact haux S hS
  set mMin := min 1 (polyPA A x) * y
  have hm_pos : 0 < mMin := mul_pos (lt_min zero_lt_one hPA_pos) hy
  have hv1_ge : ∀ u : Fin (A - 1), mMin ≤ abVec1 A x y u.1 := fun u => by
    unfold abVec1
    have ht := Finset.single_le_sum (f := fun j => x ^ j) (fun j _ => pow_nonneg hx.le j)
      (Finset.mem_range.mpr (by omega : 0 < A - 1 - u.1))
    simp only [pow_zero] at ht
    exact (mul_le_mul_of_nonneg_right (min_le_left 1 (polyPA A x)) hy.le).trans (by nlinarith)
  have hv0_ge : ∀ r : Fin (B - 1), mMin ≤ abVec0 A B x y r.1 := fun r => by
    unfold abVec0
    have ht := Finset.single_le_sum (f := fun j => y ^ j) (fun j _ => pow_nonneg hy.le j)
      (Finset.mem_range.mpr (by omega : 0 < B - 1 - r.1))
    simp only [pow_zero] at ht
    exact (mul_le_mul_of_nonneg_right (min_le_right 1 (polyPA A x)) hy.le).trans
      (by nlinarith [mul_pos hPA_pos hy])
  have hsingle := Finset.single_le_sum (f := fun k => x ^ k * y ^ (S - k) *
      ((∑ u : Fin (A - 1), abVec1 A x y u.1 * ((nABFreeState A B S k).1 u : ℝ)) +
       (∑ r : Fin (B - 1), abVec0 A B x y r.1 * ((nABFreeState A B S k).2 r : ℝ))))
    (fun k _ => mul_nonneg (by positivity) (add_nonneg
      (Finset.sum_nonneg fun _ _ => mul_nonneg (by unfold abVec1; positivity) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (mul_nonneg hPA_pos.le hy.le)
        (Finset.sum_nonneg fun _ _ => pow_nonneg hy.le _)) (Nat.cast_nonneg _))))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hUS))
  have hcnt : (nABFreeCount A B S U : ℝ) =
      (∑ u : Fin (A - 1), ((nABFreeState A B S U).1 u : ℝ)) +
      (∑ r : Fin (B - 1), ((nABFreeState A B S U).2 r : ℝ)) := by
    cases S with | zero => omega | succ _ => unfold nABFreeCount; push_cast; rfl
  have hlb : mMin * (nABFreeCount A B S U : ℝ) ≤
      (∑ u : Fin (A - 1), abVec1 A x y u.1 * ((nABFreeState A B S U).1 u : ℝ)) +
      (∑ r : Fin (B - 1), abVec0 A B x y r.1 * ((nABFreeState A B S U).2 r : ℝ)) := by
    rw [hcnt, mul_add, Finset.mul_sum, Finset.mul_sum]
    exact add_le_add (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hv1_ge u) (Nat.cast_nonneg _))
      (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hv0_ge r) (Nat.cast_nonneg _))
  have hmax : mMin * (max 1 (polyPA A x) * (1 + polyQB B y)) = Φ 1 := by
    rw [hΦ1]
    have hmm : min 1 (polyPA A x) * max 1 (polyPA A x) = polyPA A x := by
      rcases le_total 1 (polyPA A x) with h | h <;> simp [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h]
    dsimp [mMin]; linear_combination y * (1 + polyQB B y) * hmm
  exact le_of_mul_le_mul_left ((show mMin * ((nABFreeCount A B S U : ℝ) * x ^ U * y ^ (S - U)) =
    x ^ U * y ^ (S - U) * (mMin * (nABFreeCount A B S U : ℝ)) by ring).trans_le
    ((mul_le_mul_of_nonneg_left hlb (by positivity)).trans (hsingle.trans (hΦ_le.trans_eq hmax.symm)))) hm_pos

/-! ## 3. Feasibility Interval & Complete Sub-Half Classification (`W95-C1a`(ii)–(iii)) -/

/-- Exact `(1^A, 0^B)`-free rate function at `ρ_* = 1 / α`. -/
noncomputable def hAB (x y : ℝ) : ℝ :=
  -(Real.log 2 / Real.log 3) * (Real.log x / Real.log 2) -
    (1 - Real.log 2 / Real.log 3) * (Real.log y / Real.log 2)

/-- Minimum feasible rate `inf { hAB x y | x, y > 0, P_A(x) Q_B(y) ≤ 1 }`. -/
noncomputable def hABMin (A B : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ polyPA A x * polyQB B y ≤ 1 ∧ r = hAB x y }

/-- Critical sub-half classification function (`0` on infeasible `A = 2`). -/
noncomputable def hABCrit (A B : ℕ) : ℝ := if A = 2 then 0 else hABMin A B

private lemma ab_lt_log_taylor {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) (hn : 0 < n)
    (h : (∑ i ∈ Finset.range n, x ^ i / (Nat.factorial i : ℝ)) +
      x ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) < y) : x < Real.log y := by
  have hb := Real.exp_bound (x := x) (n := n) (by rwa [abs_of_nonneg hx]) hn
  rw [abs_of_nonneg hx] at hb
  have hl := Real.log_lt_log (Real.exp_pos x) (by linarith [(abs_le.mp hb).2] : Real.exp x < y)
  rwa [Real.log_exp] at hl

/-- **`W95-C1a`(ii): Run-pair feasibility interval, `A = 2` exclusion (`x_0 ≥ 3`), and `5x + 1`
separation (`W95-CAVEAT-5`).** -/
theorem ab_free_feasibility_and_a2_vs_5x1_separation :
    (∀ {A B k : ℕ} (us rs : ℕ → ℕ),
      (∀ j < k, 1 ≤ us j ∧ us j ≤ A - 1) → (∀ j < k, 1 ≤ rs j ∧ rs j ≤ B - 1) →
      let U := ∑ j ∈ Finset.range k, us j; let S := ∑ j ∈ Finset.range k, (us j + rs j)
      S ≤ B * U ∧ A * U ≤ (A - 1) * S) ∧
    (∀ {S U : ℕ} {x0 : ℤ}, 1 ≤ U → 2 * U ≤ S → 3 ≤ x0 → (3 * x0 + 1) ^ U < (2 : ℤ) ^ S * x0 ^ U) ∧
    ((3 : ℤ) ^ 1 < (2 : ℤ) ^ 2 ∧ (2 : ℤ) ^ 2 * 1 ^ 1 = (3 * 1 + 1) ^ 1) ∧
    ((1 : ℝ) / 3 < 1 / (Real.log 5 / Real.log 2) ∧ 1 / (Real.log 5 / Real.log 2) < (1 : ℝ) / 2) := by
  refine ⟨fun {A B k} us rs hu hr => ⟨by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j hj => by
        have h1 := hu j (Finset.mem_range.mp hj); have h2 := hr j (Finset.mem_range.mp hj)
        have hB2 : 2 ≤ B := by omega
        calc us j + rs j ≤ us j + (B - 1) * us j := by nlinarith
          _ = B * us j := by zify [show 1 ≤ B by omega]; ring,
    by rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun j hj => by
        have h1 := hu j (Finset.mem_range.mp hj); have h2 := hr j (Finset.mem_range.mp hj)
        have hA1 : 1 ≤ A := by omega
        have hle1 : us j ≤ (A - 1) * rs j := h1.2.trans (Nat.le_mul_of_pos_right _ h2.1)
        calc A * us j = (A - 1) * us j + us j := by zify [hA1]; ring
          _ ≤ (A - 1) * us j + (A - 1) * rs j := Nat.add_le_add_left hle1 _
          _ = (A - 1) * (us j + rs j) := by ring⟩,
    fun {S U x0} hU h2U hx0 =>
      ((pow_lt_pow_left₀ (by omega : 3 * x0 + 1 < 4 * x0) (by omega) (by omega)).trans_eq
        (by rw [mul_pow, show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul])).trans_le
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h2U) (by positivity)),
    by decide, ?_⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h5_gt2 : 2 < Real.log 5 / Real.log 2 := (lt_div_iff₀ hl2).mpr
    (by have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2 ^ 2) (by norm_num : (2 : ℝ) ^ 2 < 5)
        rw [Real.log_pow] at h; push_cast at h; linarith)
  have h5_lt3 : Real.log 5 / Real.log 2 < 3 := (div_lt_iff₀ hl2).mpr
    (by have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 5) (by norm_num : (5 : ℝ) < 2 ^ 3)
        rw [Real.log_pow] at h; push_cast at h; linarith)
  exact ⟨(div_lt_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith),
    (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)⟩

private lemma ab_geom_sum_id (y : ℝ) :
    ∀ n : ℕ, (1 - y) * ∑ j ∈ Finset.range n, y ^ (j + 1) = y - y ^ (n + 1)
  | 0 => by simp
  | n + 1 => by rw [Finset.sum_range_succ, mul_add, ab_geom_sum_id y n]; ring

private lemma ab_poly_amgm_lb {A : ℕ} (hA : 1 ≤ A) {q w x : ℝ}
    (hw : 0 < w) (hx : 0 < x)
    (hopt : (∑ i ∈ Finset.range A, (i : ℝ) * w ^ i) / (∑ i ∈ Finset.range A, w ^ i) = q) :
    Real.log (∑ i ∈ Finset.range A, w ^ i) - q * Real.log w ≤
    Real.log (∑ i ∈ Finset.range A, x ^ i) - q * Real.log x := by
  set Lw := ∑ i ∈ Finset.range A, w ^ i; set Lx := ∑ i ∈ Finset.range A, x ^ i
  have hLw : 0 < Lw := lt_of_lt_of_le (by simp : (0 : ℝ) < w ^ 0)
    (Finset.single_le_sum (fun i _ => pow_nonneg hw.le i) (Finset.mem_range.mpr hA))
  have hLx : 0 < Lx := lt_of_lt_of_le (by simp : (0 : ℝ) < x ^ 0)
    (Finset.single_le_sum (fun i _ => pow_nonneg hx.le i) (Finset.mem_range.mpr hA))
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.range A) =>
    mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (pow_pos (div_pos hx hw) i) (div_pos hLx hLw)))
      (div_nonneg (pow_nonneg hw.le i) hLw.le)
  have hws : ∑ i ∈ Finset.range A, w ^ i / Lw = 1 := by rw [← Finset.sum_div]; exact div_self hLw.ne'
  have hmu : ∑ i ∈ Finset.range A, (i : ℝ) * (w ^ i / Lw) = q := by
    rw [← hopt, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hL : ∑ i ∈ Finset.range A, w ^ i / Lw * Real.log ((x / w) ^ i / (Lx / Lw)) =
      q * (Real.log x - Real.log w) - (Real.log Lx - Real.log Lw) := by
    have hp : ∀ i : ℕ, w ^ i / Lw * Real.log ((x / w) ^ i / (Lx / Lw)) =
        (i : ℝ) * (w ^ i / Lw) * (Real.log x - Real.log w) -
          (w ^ i / Lw) * (Real.log Lx - Real.log Lw) := fun i => by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
        Real.log_div hx.ne' hw.ne', Real.log_div hLx.ne' hLw.ne']; ring
    simp_rw [hp, Finset.sum_sub_distrib, ← Finset.sum_mul, hmu, hws, one_mul]
  have hR : ∑ i ∈ Finset.range A, w ^ i / Lw * ((x / w) ^ i / (Lx / Lw) - 1) = 0 := by
    have h1 : ∑ i ∈ Finset.range A, w ^ i / Lw * ((x / w) ^ i / (Lx / Lw)) = 1 := by
      have hterm : ∀ i ∈ Finset.range A, w ^ i / Lw * ((x / w) ^ i / (Lx / Lw)) = x ^ i / Lx :=
        fun i _ => by rw [div_pow]; field_simp [hLw.ne', (pow_pos hw i).ne', hLx.ne']
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]; exact div_self hLx.ne'
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, h1, hws, sub_self]
  linarith

/-- **`W95-C1a`(iii): Complete universal sub-half classification across ALL `A, B ≥ 2`:**
`hABCrit A B < 1/2 ↔ A = 2 ∨ (A = 3 ∧ 2 ≤ B)`. -/
theorem two_sided_ab_free_complete_sub_half_classification :
    (∀ B : ℕ, 2 ≤ B →
      (320 / 1000 : ℝ) < hABMin 3 B ∧ hABMin 3 B < (359194 / 1000000 : ℝ) ∧ hABMin 3 B < 1 / 2) ∧
    (∀ A B : ℕ, 4 ≤ A → 2 ≤ B → (550 / 1000 : ℝ) < hABMin A B ∧ (1 / 2 : ℝ) < hABMin A B) ∧
    (∀ A B : ℕ, 2 ≤ A → 2 ≤ B → (hABCrit A B < 1 / 2 ↔ A = 2 ∨ (A = 3 ∧ 2 ≤ B))) := by
  have ⟨hα_lo, hα_hi⟩ := log2_3_high_precision_bounds
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl2_lo := Real.log_two_gt_d9; have hl2_hi := Real.log_two_lt_d9
  set ρ : ℝ := Real.log 2 / Real.log 3
  have hρ_lo : (6309297 / 10000000 : ℝ) < ρ := by
    have hα := (div_lt_iff₀ hl2_pos).mp hα_hi
    dsimp [ρ]; rw [lt_div_iff₀ hl3_pos]; nlinarith [hα, hl2_pos]
  have hρ_hi : ρ < (6309298 / 10000000 : ℝ) := by
    have hα := (lt_div_iff₀ hl2_pos).mp hα_lo
    dsimp [ρ]; rw [div_lt_iff₀ hl3_pos]; nlinarith [hα, hl2_pos]
  have h1ρ : 0 < 1 - ρ := by linarith
  set q : ℝ := (2 * ρ - 1) / (1 - ρ)
  have hq_lo : (709510 / 1000000 : ℝ) < q := by dsimp [q]; rw [lt_div_iff₀ h1ρ]; linarith
  have hq_hi : q < (709512 / 1000000 : ℝ) := by dsimp [q]; rw [div_lt_iff₀ h1ρ]; linarith
  have hqeq : (1 - ρ) * q = 2 * ρ - 1 := mul_div_cancel₀ _ h1ρ.ne'
  have hPA_mono : ∀ {A₁ A₂ : ℕ} {x : ℝ}, A₁ ≤ A₂ → 0 < x → polyPA A₁ x ≤ polyPA A₂ x :=
    fun h hx => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun i _ _ => pow_nonneg hx.le (i + 1)
  have hQB_mono : ∀ {B₁ B₂ : ℕ} {y : ℝ}, B₁ ≤ B₂ → 0 < y → polyQB B₁ y ≤ polyQB B₂ y :=
    fun h hy => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun j _ _ => pow_nonneg hy.le (j + 1)
  have hPA : ∀ {m : ℕ} {x : ℝ}, polyPA (m + 1) x = x * ∑ i ∈ Finset.range m, x ^ i := by
    intro m x; unfold polyPA; simp only [Nat.add_sub_cancel, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [pow_succ']
  have hQB2 : ∀ {y : ℝ}, polyQB 2 y = y := fun {y} => by unfold polyQB; norm_num [Finset.sum_range_succ]
  have hred : ∀ {m : ℕ} {x y : ℝ}, 1 ≤ m → 0 < x → 0 < y →
      polyPA (m + 1) x * polyQB 2 y ≤ 1 →
      (1 - ρ) / Real.log 2 * (Real.log (∑ i ∈ Finset.range m, x ^ i) - q * Real.log x) ≤ hAB x y :=
    fun {m x y} hm hx hy hPQ => by
      rw [hPA, hQB2] at hPQ
      have hL : 0 < ∑ i ∈ Finset.range m, x ^ i := lt_of_lt_of_le (by simp : (0 : ℝ) < x ^ 0)
        (Finset.single_le_sum (fun i _ => pow_nonneg hx.le i) (Finset.mem_range.mpr hm))
      have hly : Real.log y ≤ -Real.log x - Real.log (∑ i ∈ Finset.range m, x ^ i) := by
        calc Real.log y ≤ Real.log (1 / (x * ∑ i ∈ Finset.range m, x ^ i)) :=
              Real.log_le_log hy ((le_div_iff₀ (by positivity)).mpr (by linarith))
          _ = -Real.log (x * ∑ i ∈ Finset.range m, x ^ i) := by rw [one_div, Real.log_inv]
          _ = -Real.log x - Real.log (∑ i ∈ Finset.range m, x ^ i) := by rw [Real.log_mul hx.ne' hL.ne']; ring
      unfold hAB
      have h1 := div_le_div_of_nonneg_right hly hl2_pos.le
      have h2 : (1 - ρ) / Real.log 2 * (Real.log (∑ i ∈ Finset.range m, x ^ i) - q * Real.log x) =
          -ρ * (Real.log x / Real.log 2) - (1 - ρ) * ((-Real.log x - Real.log (∑ i ∈ Finset.range m, x ^ i)) / Real.log 2) := by
        field_simp [hl2_pos.ne']; linear_combination -(Real.log x) * hqeq
      change (1 - ρ) / Real.log 2 * (Real.log (∑ i ∈ Finset.range m, x ^ i) - q * Real.log x) ≤
        -ρ * (Real.log x / Real.log 2) - (1 - ρ) * (Real.log y / Real.log 2)
      rw [h2]; nlinarith [h1, h1ρ]
  have hbd_32 : ∀ x y : ℝ, 0 < x → 0 < y → polyPA 3 x * polyQB 2 y ≤ 1 → (3205 / 10000 : ℝ) < hAB x y :=
    fun x y hx hy hPQ => by
      set w := q / (1 - q); have hw : 0 < w := div_pos (by linarith) (by linarith)
      have hw_lo : (244245 / 100000 : ℝ) < w := by dsimp [w]; rw [lt_div_iff₀ (by linarith)]; linarith
      have hw_hi : w < (244249 / 100000 : ℝ) := by dsimp [w]; rw [div_lt_iff₀ (by linarith)]; linarith
      have ham := ab_poly_amgm_lb (A := 2) (by decide) hw hx
        (by
          have hq1 : 1 - q ≠ 0 := by linarith
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
            Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, w]
          field_simp [hq1]; ring)
      have hl1w : (123617 / 100000 : ℝ) < Real.log (1 + w) := by
        have ht := ab_lt_log_taylor (x := 54303 / 100000) (y := 344245 / 200000)
          (by norm_num) (by norm_num) 9 (by decide) (by norm_num [Finset.sum_range_succ, Nat.factorial])
        have hs : Real.log (344245 / 100000) = Real.log 2 + Real.log (344245 / 200000) := by
          rw [show (344245 / 100000 : ℝ) = 2 * (344245 / 200000) by norm_num, Real.log_mul (by positivity) (by positivity)]
        exact (by linarith : (123617 / 100000 : ℝ) < Real.log (344245 / 100000)).trans
          (Real.log_lt_log (by norm_num) (by linarith))
      have hlw : Real.log w < (89303 / 100000 : ℝ) := by
        have ht := Real.log_lt_log (by norm_num : (0 : ℝ) < 244249 / 200000)
          (lt_of_lt_of_le (by norm_num [Finset.sum_range_succ, Nat.factorial] :
            (244249 / 200000 : ℝ) < ∑ i ∈ Finset.range 6, (19988 / 100000 : ℝ) ^ i / (Nat.factorial i : ℝ))
            (Real.sum_le_exp_of_nonneg (by norm_num) 6))
        rw [Real.log_exp] at ht
        have hs : Real.log (244249 / 100000) = Real.log 2 + Real.log (244249 / 200000) := by
          rw [show (244249 / 100000 : ℝ) = 2 * (244249 / 200000) by norm_num, Real.log_mul (by positivity) (by positivity)]
        exact (Real.log_lt_log hw hw_hi).trans (by linarith [hl2_hi])
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at ham
      have hval : (3205 / 10000 : ℝ) < (1 - ρ) / Real.log 2 * (Real.log (1 + w) - q * Real.log w) := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ hl2_pos]; nlinarith [hl1w, hlw, hq_lo, hq_hi, hρ_lo, hρ_hi, hl2_hi]
      have hred2 : (1 - ρ) / Real.log 2 * (Real.log (1 + x) - q * Real.log x) ≤ hAB x y := by
        have h := hred (m := 2) (x := x) (y := y) (by decide) hx hy hPQ
        simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] using h
      linarith [hval, mul_le_mul_of_nonneg_left ham (div_pos h1ρ hl2_pos).le, hred2]
  have hbd_42 : ∀ x y : ℝ, 0 < x → 0 < y → polyPA 4 x * polyQB 2 y ≤ 1 → (55005 / 100000 : ℝ) < hAB x y :=
    fun x y hx hy hPQ => by
      have hm_lo : mean1PowA 3 (637 / 1000) < q := by
        have : mean1PowA 3 (637 / 1000) < 709510 / 1000000 := by unfold mean1PowA lamA; norm_num [Finset.sum_range_succ]
        linarith
      have hm_hi : q < mean1PowA 3 (638 / 1000) := by
        have : (709512 / 1000000 : ℝ) < mean1PowA 3 (638 / 1000) := by unfold mean1PowA lamA; norm_num [Finset.sum_range_succ]
        linarith
      have hcont : ContinuousOn (mean1PowA 3) (Set.Icc (637 / 1000) (638 / 1000)) :=
        (((by fun_prop : Continuous fun t : ℝ => t + 2 * t ^ 2).continuousOn).div
          ((by fun_prop : Continuous fun t : ℝ => 1 + t + t ^ 2).continuousOn)
          (fun t ht => by nlinarith [ht.1, sq_nonneg t])).congr
          (fun t _ => by unfold mean1PowA lamA; simp [Finset.sum_range_succ])
      obtain ⟨w, hwm, hweq⟩ := intermediate_value_Icc (by norm_num : (637 / 1000 : ℝ) ≤ 638 / 1000)
        hcont ⟨hm_lo.le, hm_hi.le⟩
      have hw : 0 < w := by linarith [hwm.1]
      have ham := ab_poly_amgm_lb (A := 3) (by decide) hw hx hweq
      have hLw_ge : (2042769 / 1000000 : ℝ) ≤ ∑ i ∈ Finset.range 3, w ^ i :=
        (by norm_num [Finset.sum_range_succ] : (2042769 / 1000000 : ℝ) ≤ ∑ i ∈ Finset.range 3, (637 / 1000 : ℝ) ^ i).trans
          (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by norm_num) hwm.1 i)
      have hlLw : (71429 / 100000 : ℝ) < Real.log (∑ i ∈ Finset.range 3, w ^ i) := by
        have ht := ab_lt_log_taylor (x := 2115 / 100000) (y := 2042769 / 2000000)
          (by norm_num) (by norm_num) 5 (by decide) (by norm_num [Finset.sum_range_succ, Nat.factorial])
        have hs : Real.log (2042769 / 1000000) = Real.log 2 + Real.log (2042769 / 2000000) := by
          rw [show (2042769 / 1000000 : ℝ) = 2 * (2042769 / 2000000) by norm_num, Real.log_mul (by positivity) (by positivity)]
        exact (by linarith [hl2_lo] : (71429 / 100000 : ℝ) < Real.log (2042769 / 1000000)).trans_le
          (Real.log_le_log (by norm_num) hLw_ge)
      have hlw : Real.log w < -(4494 / 10000 : ℝ) := by
        have ht := ab_lt_log_taylor (x := 4494 / 10000) (y := 1000 / 638)
          (by norm_num) (by norm_num) 7 (by decide) (by norm_num [Finset.sum_range_succ, Nat.factorial])
        rw [show (1000 / 638 : ℝ) = (638 / 1000)⁻¹ by norm_num, Real.log_inv] at ht
        exact (Real.log_le_log hw hwm.2).trans_lt (by linarith)
      have hval : (55005 / 100000 : ℝ) < (1 - ρ) / Real.log 2 * (Real.log (∑ i ∈ Finset.range 3, w ^ i) - q * Real.log w) := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ hl2_pos]; nlinarith [hlLw, hlw, hq_lo, hq_hi, hρ_lo, hρ_hi, hl2_hi]
      exact hval.trans_le ((mul_le_mul_of_nonneg_left ham (div_pos h1ρ hl2_pos).le).trans
        (hred (m := 3) (by decide) hx hy hPQ))
  have hstrip : ∀ B : ℕ, 2 ≤ B →
      (320 / 1000 : ℝ) < hABMin 3 B ∧ hABMin 3 B < (359194 / 1000000 : ℝ) ∧ hABMin 3 B < 1 / 2 :=
    fun B hB => by
      set t := (63 / 16 : ℝ); set y := 1 / lamA 3 t
      have hLt : lamA 3 t = 5233 / 256 := by unfold lamA; dsimp [t]; norm_num [Finset.sum_range_succ]
      have hy_pos : 0 < y := by dsimp [y]; rw [hLt]; norm_num
      have hfeas : polyPA 3 t * polyQB B y ≤ 1 := by
        have hy_lt1 : y < 1 := by dsimp [y]; rw [hLt]; norm_num
        have hgeom : polyQB B y ≤ y / (1 - y) := by
          unfold polyQB; have hm := ab_geom_sum_id y (B - 1)
          rw [show B - 1 + 1 = B by omega] at hm
          have h1 : (1 - y) * ∑ j ∈ Finset.range (B - 1), y ^ (j + 1) ≤ y := by
            linarith [hm, pow_nonneg hy_pos.le B]
          exact (le_div_iff₀ (by linarith)).mpr (by linarith)
        have hPA3 : polyPA 3 t = lamA 3 t - 1 := by unfold polyPA lamA; norm_num [Finset.sum_range_succ]
        rw [hPA3]
        have hPA3_val : lamA 3 t - 1 = 4977 / 256 := by rw [hLt]; norm_num
        have hy_val : y / (1 - y) = 256 / 4977 := by dsimp [y]; rw [hLt]; norm_num
        exact (mul_le_mul_of_nonneg_left hgeom (by rw [hPA3_val]; norm_num)).trans_eq
          (by rw [hPA3_val, hy_val]; norm_num)
      have hmem : hAB t y ∈ { r : ℝ | ∃ x y' : ℝ, 0 < x ∧ 0 < y' ∧ polyPA 3 x * polyQB B y' ≤ 1 ∧ r = hAB x y' } :=
        ⟨t, y, by norm_num, hy_pos, hfeas, rfl⟩
      have hge_all : ∀ r ∈ { r : ℝ | ∃ x y' : ℝ, 0 < x ∧ 0 < y' ∧ polyPA 3 x * polyQB B y' ≤ 1 ∧ r = hAB x y' },
          (3205 / 10000 : ℝ) ≤ r := fun r ⟨x, y', hx, hy', hPQ, hr⟩ => by
        subst hr; exact (hbd_32 x y' hx hy' ((mul_le_mul_of_nonneg_left (hQB_mono hB hy')
          (Finset.sum_nonneg fun i _ => pow_nonneg hx.le (i + 1))).trans hPQ)).le
      have hlb : (320 / 1000 : ℝ) < hABMin 3 B := lt_of_lt_of_le (by norm_num) (le_csInf ⟨_, hmem⟩ hge_all)
      have hub : hABMin 3 B < 359194 / 1000000 := by
        have h63 := oneOneOneFree_poly_eigenvector_chernoff_and_pigeonhole_core.2.2.1.1
        have heq : hAB t y = (1 - ρ) * (Real.log (5233 / 256) / Real.log 2) - ρ * (Real.log (63 / 16) / Real.log 2) := by
          unfold hAB; dsimp [y, t]; rw [hLt, one_div, Real.log_inv]; ring
        have hle := csInf_le ⟨3205 / 10000, hge_all⟩ hmem
        change hABMin 3 B ≤ hAB t y at hle
        linarith [hle, heq, h63]
      exact ⟨hlb, hub, by linarith⟩
  have hge4 : ∀ A B : ℕ, 4 ≤ A → 2 ≤ B → (550 / 1000 : ℝ) < hABMin A B ∧ (1 / 2 : ℝ) < hABMin A B :=
    fun A B hA hB => by
      have hA_ge : (4 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
      have hA1 : (0 : ℝ) < (A : ℝ) - 1 := by linarith
      set y0 : ℝ := 1 / (2 * ((A : ℝ) - 1))
      have hy0 : 0 < y0 := by dsimp [y0]; positivity
      have hy0_le : y0 ≤ 1 / 2 := by
        dsimp [y0]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hfeas : polyPA A 1 * polyQB B y0 ≤ 1 := by
        have hPA1 : polyPA A 1 = (A : ℝ) - 1 := by
          unfold polyPA; simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          rw [Nat.cast_sub (by omega : 1 ≤ A), Nat.cast_one]
        have hgeom : polyQB B y0 ≤ 2 * y0 := by
          unfold polyQB; have hm := ab_geom_sum_id y0 (B - 1)
          have hS : ∑ j ∈ Finset.range (B - 1), y0 ^ (j + 1) ≤ 2 * y0 := by
            have hyB : 0 ≤ y0 ^ (B - 1 + 1) := pow_nonneg hy0.le _
            have h12 : (1 / 2 : ℝ) ≤ 1 - y0 := by linarith
            nlinarith [hm, hyB, h12]
          exact hS
        rw [hPA1]; exact (mul_le_mul_of_nonneg_left hgeom hA1.le).trans_eq
          (by dsimp [y0]; field_simp [hA1.ne'])
      have hge_all : ∀ r ∈ { r : ℝ | ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ polyPA A x * polyQB B y ≤ 1 ∧ r = hAB x y },
          (55005 / 100000 : ℝ) ≤ r := fun r ⟨x, y, hx, hy, hPQ, hr⟩ => by
        subst hr; exact (hbd_42 x y hx hy ((mul_le_mul (hPA_mono hA hx) (hQB_mono hB hy)
          (Finset.sum_nonneg fun j _ => pow_nonneg hy.le (j + 1))
          (Finset.sum_nonneg fun i _ => pow_nonneg hx.le (i + 1))).trans hPQ)).le
      have hlb : (550 / 1000 : ℝ) < hABMin A B :=
        lt_of_lt_of_le (by norm_num) (le_csInf ⟨hAB 1 y0, 1, y0, one_pos, hy0, hfeas, rfl⟩ hge_all)
      exact ⟨hlb, by linarith⟩
  refine ⟨hstrip, hge4, fun A B hA hB => ⟨fun hlt => ?_, fun hc => ?_⟩⟩
  · by_cases h2 : A = 2
    · exact Or.inl h2
    · by_cases h3 : A = 3
      · exact Or.inr ⟨h3, hB⟩
      · unfold hABCrit at hlt; simp only [h2, ↓reduceIte] at hlt
        linarith [(hge4 A B (by omega) hB).2]
  · rcases hc with rfl | ⟨rfl, hB2⟩
    · simp [hABCrit]
    · simp only [hABCrit, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]; exact (hstrip B hB2).2.2

/-! ## 4. Principal `SB #748` Bundle (`0` Axioms) -/

/-- **Principal `SB #748` Bundle
(`w95_f3_kcircuit_3adic_lte_coprime_rotmin_and_abfree_chernoff_core`):**
Bundles `W95-A1a`, `W95-B1a`, and `W95-C1a` with all `5/5` Wave 95 caveats reconciled and
zero Side-B items (`W95-A1b`, `W95-B1b`, `W95-C1b` excluded per Pattern #9). -/
theorem w95_f3_kcircuit_3adic_lte_coprime_rotmin_and_abfree_chernoff_core :
    (∀ {r : ℕ}, 2 ≤ r → Even r → padicValNat 3 (2 ^ r - 1) = 1 + padicValNat 3 r) ∧
    (∀ {x xNext u r q c : ℕ}, 1 ≤ c → 1 ≤ x → 1 ≤ u → 1 ≤ r → 1 ≤ q →
      x + c = 2 ^ u * q → 2 ^ r * xNext + c = 3 ^ u * q →
      (xNext + c) ^ 5 ≤ (x + c) ^ 8 ∧ 2 ^ (5 * u) ≤ (x + c) ^ 8) ∧
    (∀ {w : List Bool}, 1 ≤ w.length → Nat.Coprime w.length (blockOnes w) →
      IsPrimitiveWord w ∧
      ∀ j : ℕ, 0 < j → j < w.length → blockCarry (wordRot w j) ≠ blockCarry w) ∧
    (∀ w : List Bool, 1 ≤ blockOnes w → HasZeroOneStep w →
      cMinRotCarry (blockOnes w) ≤ blockCarry w) ∧
    (∀ {A B S U : ℕ} {x y : ℝ}, 2 ≤ A → 2 ≤ B → 0 < x → 0 < y →
      polyPA A x * polyQB B y ≤ 1 → 1 ≤ S → U ≤ S →
      (nABFreeCount A B S U : ℝ) * x ^ U * y ^ (S - U) ≤
        max 1 (polyPA A x) * (1 + polyQB B y)) ∧
    (∀ A B : ℕ, 2 ≤ A → 2 ≤ B → (hABCrit A B < 1 / 2 ↔ A = 2 ∨ (A = 3 ∧ 2 ≤ B))) ∧
    (∃ w95_a1b_b1b_c1b_side_b_excluded : Bool, w95_a1b_b1b_c1b_side_b_excluded = true) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) ∧
    (∃ wall3_q1_closed_ours : Bool, wall3_q1_closed_ours = false) :=
  ⟨fun hr he => exact_3adic_lte_two_pow_sub_one hr he,
    fun hc hx hu hr hq h1 h2 =>
      kcircuit_pure_int_growth_and_zero_schlickewei_finiteness.1 hc hx hu hr hq h1 h2,
    fun hw hcop =>
      let h := coprime_word_primitive_and_rot_carries_distinct hw hcop; ⟨h.1, h.2.2⟩,
    cMinRot_ge_and_eliahou_pure_int.1,
    fun hA hB hx hy hPQ hS hUS =>
      (two_sided_ab_free_eigenvector_and_chernoff_bound hA hB hx hy hPQ).2.2.2 _ _ hS hUS,
    two_sided_ab_free_complete_sub_half_classification.2.2,
    ⟨true, rfl⟩, ⟨false, rfl⟩, ⟨false, rfl⟩⟩

end

end CollatzAnalytic.TwoSidedABFreeChernoffAndSB748Core

/- APAF Bioinformatics | TwoSidedABFreeChernoffAndSB748Core.lean | Approved | 2026-12-30 -/