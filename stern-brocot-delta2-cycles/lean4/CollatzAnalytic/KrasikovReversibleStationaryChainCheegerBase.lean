/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Reversible Stationary Chain, Adjoint Pairing, & Cheeger Symmetry (`SB #710` Base)

Unconditional, non-closing Side-A finite-state Markov-chain algebra using pure `Finset` sums
(`collatz_conjecture_closed = false`; zero `MeasureTheory`, zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero legacy hub imports):
`matMul`/`matPow`/`matVec`/`l2Inner`/`l2NormSq`/`l2Mean`/`l2Var`, exact `ν`-adjoint `adjKernel`,
reversible symmetrisation `revSymKernel` (detailed balance, quadratic form, Cauchy-Schwarz
contraction, Dirichlet form, strict/Doeblin spectral gaps, point-variance identity), exact
Cheeger symmetry `Φ_{Q^*}(S) = Φ_Q(S)`, fibre-compression factorisation, and disjoint-output-fibre
degeneracy (`gap_K = 0`).
-/

namespace CollatzAnalytic.KrasikovReversibleStationaryChainCheegerBase

open scoped BigOperators

section Defs

variable {α β : Type*} [Fintype α]

/-- Finite-state matrix product, matrix power (`Q^0 = I`), and matrix-vector action. -/
def matMul (A B : α → α → ℝ) (x z : α) : ℝ := ∑ y : α, A x y * B y z
def matPow [DecidableEq α] (Q : α → α → ℝ) : ℕ → α → α → ℝ
  | 0, x, y => if x = y then 1 else 0
  | m + 1, x, y => matMul (matPow Q m) Q x y
def matVec (A : α → α → ℝ) (g : α → ℝ) (x : α) : ℝ := ∑ y : α, A x y * g y
/-- Weighted `L^2(ν)` inner product, squared norm, mean, and variance. -/
def l2Inner (ν f g : α → ℝ) : ℝ := ∑ x : α, ν x * f x * g x
def l2NormSq (ν g : α → ℝ) : ℝ := ∑ x : α, ν x * g x ^ 2
def l2Mean (ν g : α → ℝ) : ℝ := ∑ x : α, ν x * g x
def l2Var (ν g : α → ℝ) : ℝ := ∑ x : α, ν x * (g x - l2Mean ν g) ^ 2
/-- Preconditions for a stochastic kernel `Q` with strictly positive stationary law `ν`. -/
structure IsStationaryChain (Q : α → α → ℝ) (ν : α → ℝ) : Prop where
  q_nonneg : ∀ x y, 0 ≤ Q x y
  q_row_sum : ∀ x, ∑ y : α, Q x y = 1
  nu_pos : ∀ x, 0 < ν x
  nu_sum : ∑ x : α, ν x = 1
  nu_stat : ∀ y, ∑ x : α, ν x * Q x y = ν y
/-- Exact `ν`-adjoint `Q^*(y, x) = (ν(x) / ν(y)) Q(x, y)` and reversible `K = Q^* Q`. -/
noncomputable def adjKernel (Q : α → α → ℝ) (ν : α → ℝ) (y x : α) : ℝ := (ν x / ν y) * Q x y
noncomputable def revSymKernel (Q : α → α → ℝ) (ν : α → ℝ) (y z : α) : ℝ :=
  matMul (adjKernel Q ν) Q y z
/-- Subset mass, outgoing edge flow, Cheeger conductance ratio, fibre mass, and block indicator. -/
def setMass (ν : α → ℝ) (S : Finset α) : ℝ := ∑ x ∈ S, ν x
def edgeFlow [DecidableEq α] (Q : α → α → ℝ) (ν : α → ℝ) (S : Finset α) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ Sᶜ, ν x * Q x y
noncomputable def cheegerRatio [DecidableEq α] (Q : α → α → ℝ) (ν : α → ℝ) (S : Finset α) : ℝ :=
  edgeFlow Q ν S / setMass ν S
def fibreMass [DecidableEq β] (ν : α → ℝ) (π : α → β) (b : β) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => π x = b), ν x
def blockInd [DecidableEq β] (τ : α → β) (b : β) (y : α) : ℝ := if τ y = b then 1 else 0

end Defs

/-! ## 1. Basic Kernel & `L^2(ν)` Identities -/

section BasicAlgebra

variable {α : Type*} [Fintype α]

lemma matMul_assoc (A B C : α → α → ℝ) (x w : α) :
    matMul (matMul A B) C x w = matMul A (matMul B C) x w := by
  unfold matMul
  calc ∑ z : α, (∑ y : α, A x y * B y z) * C z w
      = ∑ z : α, ∑ y : α, A x y * (B y z * C z w) :=
          Finset.sum_congr rfl fun z _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ y : α, ∑ z : α, A x y * (B y z * C z w) := Finset.sum_comm
    _ = ∑ y : α, A x y * ∑ z : α, B y z * C z w :=
          Finset.sum_congr rfl fun y _ => (Finset.mul_sum ..).symm

lemma matPow_one [DecidableEq α] (Q : α → α → ℝ) (x y : α) :
    matPow Q 1 x y = Q x y := by
  simp [matPow, matMul]

lemma matPow_succ_left [DecidableEq α] (Q : α → α → ℝ) (m : ℕ) (x z : α) :
    matPow Q (m + 1) x z = matMul Q (matPow Q m) x z := by
  induction m generalizing x z with
  | zero => simp [matPow, matMul]
  | succ m ih =>
      show matMul (matPow Q (m + 1)) Q x z = matMul Q (matPow Q (m + 1)) x z
      have hlhs : matMul (matPow Q (m + 1)) Q x z = matMul (matMul Q (matPow Q m)) Q x z :=
        Finset.sum_congr rfl fun y _ => by rw [ih x y]
      rw [hlhs, matMul_assoc]; rfl

lemma matVec_matMul (A B : α → α → ℝ) (g : α → ℝ) (x : α) :
    matVec (matMul A B) g x = matVec A (matVec B g) x := by
  unfold matVec matMul
  calc ∑ z : α, (∑ y : α, A x y * B y z) * g z
      = ∑ z : α, ∑ y : α, A x y * (B y z * g z) :=
          Finset.sum_congr rfl fun z _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ y : α, ∑ z : α, A x y * (B y z * g z) := Finset.sum_comm
    _ = ∑ y : α, A x y * ∑ z : α, B y z * g z :=
          Finset.sum_congr rfl fun y _ => (Finset.mul_sum ..).symm

lemma matPow_nonneg [DecidableEq α] {Q : α → α → ℝ} (hQ : ∀ x y, 0 ≤ Q x y)
    (m : ℕ) (x y : α) : 0 ≤ matPow Q m x y := by
  induction m generalizing x y with
  | zero => unfold matPow; split_ifs <;> linarith
  | succ m ih => exact Finset.sum_nonneg fun z _ => mul_nonneg (ih x z) (hQ z y)

lemma matPow_row_sum [DecidableEq α] {Q : α → α → ℝ} (hrow : ∀ x, ∑ y : α, Q x y = 1)
    (m : ℕ) (x : α) : ∑ y : α, matPow Q m x y = 1 := by
  induction m generalizing x with
  | zero => simp [matPow]
  | succ m ih =>
      show ∑ y : α, ∑ z : α, matPow Q m x z * Q z y = 1
      rw [Finset.sum_comm]
      calc ∑ z : α, ∑ y : α, matPow Q m x z * Q z y
          = ∑ z : α, matPow Q m x z * ∑ y : α, Q z y :=
              Finset.sum_congr rfl fun z _ => (Finset.mul_sum ..).symm
        _ = ∑ z : α, matPow Q m x z := by simp_rw [hrow, mul_one]
        _ = 1 := ih x

lemma matPow_stationary [DecidableEq α] {Q : α → α → ℝ} {ν : α → ℝ}
    (hstat : ∀ y, ∑ x : α, ν x * Q x y = ν y) (m : ℕ) (y : α) :
    ∑ x : α, ν x * matPow Q m x y = ν y := by
  induction m generalizing y with
  | zero => simp [matPow]
  | succ m ih =>
      show ∑ x : α, ν x * ∑ z : α, matPow Q m x z * Q z y = ν y
      calc ∑ x : α, ν x * ∑ z : α, matPow Q m x z * Q z y
          = ∑ x : α, ∑ z : α, (ν x * matPow Q m x z) * Q z y :=
              Finset.sum_congr rfl fun x _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
        _ = ∑ z : α, ∑ x : α, (ν x * matPow Q m x z) * Q z y := Finset.sum_comm
        _ = ∑ z : α, (∑ x : α, ν x * matPow Q m x z) * Q z y :=
              Finset.sum_congr rfl fun z _ => (Finset.sum_mul ..).symm
        _ = ∑ z : α, ν z * Q z y := by simp_rw [ih]
        _ = ν y := hstat y

theorem matPow_isStationaryChain [DecidableEq α] {Q : α → α → ℝ} {ν : α → ℝ}
    (h : IsStationaryChain Q ν) (m : ℕ) : IsStationaryChain (matPow Q m) ν where
  q_nonneg := matPow_nonneg h.q_nonneg m
  q_row_sum := matPow_row_sum h.q_row_sum m
  nu_pos := h.nu_pos
  nu_sum := h.nu_sum
  nu_stat := matPow_stationary h.nu_stat m

lemma l2Inner_self_eq_l2NormSq (ν g : α → ℝ) : l2Inner ν g g = l2NormSq ν g :=
  Finset.sum_congr rfl fun _ _ => by ring

lemma l2Inner_comm (ν f g : α → ℝ) : l2Inner ν f g = l2Inner ν g f :=
  Finset.sum_congr rfl fun _ _ => by ring

lemma l2Var_eq_l2NormSq_sub_mean_sq {ν g : α → ℝ} (hsum : ∑ x : α, ν x = 1) :
    l2Var ν g = l2NormSq ν g - (l2Mean ν g) ^ 2 := by
  set μ := l2Mean ν g
  unfold l2Var l2NormSq
  have hpt : ∀ x : α, ν x * (g x - μ) ^ 2 = ν x * g x ^ 2 - 2 * μ * (ν x * g x) + μ ^ 2 * ν x :=
    fun _ => by ring
  calc ∑ x : α, ν x * (g x - μ) ^ 2
      = ∑ x : α, (ν x * g x ^ 2 - 2 * μ * (ν x * g x) + μ ^ 2 * ν x) :=
          Finset.sum_congr rfl fun x _ => hpt x
    _ = (∑ x : α, ν x * g x ^ 2) - 2 * μ * (∑ x : α, ν x * g x) + μ ^ 2 * (∑ x : α, ν x) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (∑ x : α, ν x * g x ^ 2) - μ ^ 2 := by
          rw [show (∑ x : α, ν x * g x) = μ from rfl, hsum]; ring

lemma l2Var_nonneg {ν g : α → ℝ} (hν : ∀ x, 0 ≤ ν x) : 0 ≤ l2Var ν g :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hν x) (sq_nonneg _)

lemma l2NormSq_nonneg {ν g : α → ℝ} (hν : ∀ x, 0 ≤ ν x) : 0 ≤ l2NormSq ν g :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hν x) (sq_nonneg _)

lemma l2NormSq_pos_of_ne_zero {ν g : α → ℝ} (hν : ∀ x, 0 < ν x) {x₀ : α} (hx₀ : g x₀ ≠ 0) :
    0 < l2NormSq ν g :=
  Finset.sum_pos' (fun x _ => mul_nonneg (hν x).le (sq_nonneg _))
    ⟨x₀, Finset.mem_univ _, mul_pos (hν x₀) (sq_pos_of_ne_zero hx₀)⟩

lemma l2Var_eq_zero_iff {ν g : α → ℝ} (hν : ∀ x, 0 < ν x) :
    l2Var ν g = 0 ↔ ∀ x : α, g x = l2Mean ν g := by
  constructor
  · intro hz x
    have hpt : ν x * (g x - l2Mean ν g) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (hν y).le (sq_nonneg _)).mp
        hz x (Finset.mem_univ x)
    linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hpt).resolve_left (hν x).ne')]
  · intro heq
    exact Finset.sum_eq_zero fun x _ => by rw [heq x, sub_self, zero_pow two_ne_zero, mul_zero]

/-! ## 2. Exact `ν`-Adjoint (Time-Reversed Bridged-Path Kernel) `Q*` -/

theorem adjKernel_nonneg {Q : α → α → ℝ} {ν : α → ℝ}
    (h : IsStationaryChain Q ν) (y x : α) : 0 ≤ adjKernel Q ν y x :=
  mul_nonneg (div_nonneg (h.nu_pos x).le (h.nu_pos y).le) (h.q_nonneg x y)

omit [Fintype α] in
theorem adjKernel_mul_nu {Q : α → α → ℝ} {ν : α → ℝ}
    (hν : ∀ y, 0 < ν y) (y x : α) : ν y * adjKernel Q ν y x = ν x * Q x y := by
  unfold adjKernel; field_simp [(hν y).ne']

theorem adjKernel_row_sum {Q : α → α → ℝ} {ν : α → ℝ}
    (h : IsStationaryChain Q ν) (y : α) : ∑ x : α, adjKernel Q ν y x = 1 := by
  unfold adjKernel
  calc ∑ x : α, ν x / ν y * Q x y
      = (∑ x : α, ν x * Q x y) / ν y := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ν y / ν y := by rw [h.nu_stat y]
    _ = 1 := div_self (h.nu_pos y).ne'

theorem adjKernel_stationary {Q : α → α → ℝ} {ν : α → ℝ}
    (h : IsStationaryChain Q ν) (x : α) : ∑ y : α, ν y * adjKernel Q ν y x = ν x := by
  calc ∑ y : α, ν y * adjKernel Q ν y x
      = ∑ y : α, ν x * Q x y := Finset.sum_congr rfl fun y _ => adjKernel_mul_nu h.nu_pos y x
    _ = ν x * ∑ y : α, Q x y := (Finset.mul_sum ..).symm
    _ = ν x := by rw [h.q_row_sum x, mul_one]

theorem adjKernel_isStationaryChain {Q : α → α → ℝ} {ν : α → ℝ}
    (h : IsStationaryChain Q ν) : IsStationaryChain (adjKernel Q ν) ν where
  q_nonneg := adjKernel_nonneg h
  q_row_sum := adjKernel_row_sum h
  nu_pos := h.nu_pos
  nu_sum := h.nu_sum
  nu_stat := adjKernel_stationary h

/-- Exact `ν`-adjoint pairing identity for arbitrary `f, g : α → ℝ`. -/
theorem adjKernel_pairing {Q : α → α → ℝ} {ν : α → ℝ}
    (hν : ∀ y, 0 < ν y) (f g : α → ℝ) :
    ∑ x : α, ∑ y : α, ν x * f x * Q x y * g y =
      ∑ y : α, ∑ x : α, ν y * g y * adjKernel Q ν y x * f x := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  calc ν x * f x * Q x y * g y
      = (ν x * Q x y) * (g y * f x) := by ring
    _ = (ν y * adjKernel Q ν y x) * (g y * f x) := by rw [adjKernel_mul_nu hν y x]
    _ = ν y * g y * adjKernel Q ν y x * f x := by ring

theorem l2Inner_matVec_adjKernel {Q : α → α → ℝ} {ν : α → ℝ}
    (hν : ∀ y, 0 < ν y) (f g : α → ℝ) :
    l2Inner ν f (matVec Q g) = l2Inner ν (matVec (adjKernel Q ν) f) g := by
  unfold l2Inner matVec
  have hlhs : ∑ x : α, ν x * f x * ∑ y : α, Q x y * g y =
      ∑ x : α, ∑ y : α, ν x * f x * Q x y * g y :=
    Finset.sum_congr rfl fun x _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hrhs : ∑ y : α, ν y * (∑ x : α, adjKernel Q ν y x * f x) * g y =
      ∑ y : α, ∑ x : α, ν y * g y * adjKernel Q ν y x * f x :=
    Finset.sum_congr rfl fun y _ => by
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hlhs, hrhs]; exact adjKernel_pairing hν f g

omit [Fintype α] in
theorem adjKernel_adjKernel {Q : α → α → ℝ} {ν : α → ℝ}
    (hν : ∀ y, 0 < ν y) (x y : α) : adjKernel (adjKernel Q ν) ν x y = Q x y := by
  unfold adjKernel; field_simp [(hν x).ne', (hν y).ne']

/-! ## 3. Exact `ν`-Reversible Multiplicative Symmetrisation `K = Q^* Q` -/

theorem revSymKernel_nonneg {Q : α → α → ℝ} {ν : α → ℝ}
    (h : IsStationaryChain Q ν) (y z : α) : 0 ≤ revSymKernel Q ν y z :=
  Finset.sum_nonneg fun x _ => mul_nonneg (adjKernel_nonneg h y x) (h.q_nonneg x z)

theorem revSymKernel_row_sum {Q : α → α → ℝ} {ν : α → ℝ}
    (h : IsStationaryChain Q ν) (y : α) : ∑ z : α, revSymKernel Q ν y z = 1 := by
  unfold revSymKernel matMul
  rw [Finset.sum_comm]
  calc ∑ x : α, ∑ z : α, adjKernel Q ν y x * Q x z
      = ∑ x : α, adjKernel Q ν y x * ∑ z : α, Q x z :=
          Finset.sum_congr rfl fun x _ => (Finset.mul_sum ..).symm
    _ = ∑ x : α, adjKernel Q ν y x := by simp_rw [h.q_row_sum, mul_one]
    _ = 1 := adjKernel_row_sum h y

/-- Exact detailed balance `ν(y) K(y, z) = ν(z) K(z, y)` for `K = Q^* Q`. -/
theorem revSymKernel_detailed_balance {Q : α → α → ℝ} {ν : α → ℝ}
    (hν : ∀ y, 0 < ν y) (y z : α) :
    ν y * revSymKernel Q ν y z = ν z * revSymKernel Q ν z y := by
  unfold revSymKernel matMul
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  calc ν y * (adjKernel Q ν y x * Q x z)
      = (ν y * adjKernel Q ν y x) * Q x z := by ring
    _ = (ν x * Q x y) * Q x z := by rw [adjKernel_mul_nu hν y x]
    _ = (ν x * Q x z) * Q x y := by ring
    _ = (ν z * adjKernel Q ν z x) * Q x y := by rw [adjKernel_mul_nu hν z x]
    _ = ν z * (adjKernel Q ν z x * Q x y) := by ring

theorem revSymKernel_stationary {Q : α → α → ℝ} {ν : α → ℝ}
    (h : IsStationaryChain Q ν) (z : α) : ∑ y : α, ν y * revSymKernel Q ν y z = ν z := by
  calc ∑ y : α, ν y * revSymKernel Q ν y z
      = ∑ y : α, ν z * revSymKernel Q ν z y :=
          Finset.sum_congr rfl fun y _ => revSymKernel_detailed_balance h.nu_pos y z
    _ = ν z * ∑ y : α, revSymKernel Q ν z y := (Finset.mul_sum ..).symm
    _ = ν z := by rw [revSymKernel_row_sum h z, mul_one]

theorem revSymKernel_isStationaryChain {Q : α → α → ℝ} {ν : α → ℝ}
    (h : IsStationaryChain Q ν) : IsStationaryChain (revSymKernel Q ν) ν where
  q_nonneg := revSymKernel_nonneg h
  q_row_sum := revSymKernel_row_sum h
  nu_pos := h.nu_pos
  nu_sum := h.nu_sum
  nu_stat := revSymKernel_stationary h

private lemma l2Inner_matVec_revSym {Q : α → α → ℝ} {ν : α → ℝ}
    (hν : ∀ y, 0 < ν y) (f g : α → ℝ) :
    l2Inner ν f (matVec (revSymKernel Q ν) g) = l2Inner ν (matVec Q f) (matVec Q g) := by
  have hcomp : matVec (revSymKernel Q ν) g = matVec (adjKernel Q ν) (matVec Q g) :=
    funext fun y => matVec_matMul (adjKernel Q ν) Q g y
  rw [hcomp]
  have h1 := l2Inner_matVec_adjKernel (Q := adjKernel Q ν) hν f (matVec Q g)
  have hinv : adjKernel (adjKernel Q ν) ν = Q :=
    funext fun x => funext fun y => adjKernel_adjKernel hν x y
  rw [hinv] at h1
  exact h1

theorem revSymKernel_self_adjoint {Q : α → α → ℝ} {ν : α → ℝ}
    (hν : ∀ y, 0 < ν y) (f g : α → ℝ) :
    l2Inner ν f (matVec (revSymKernel Q ν) g) =
      l2Inner ν (matVec (revSymKernel Q ν) f) g := by
  rw [l2Inner_matVec_revSym hν f g, l2Inner_comm ν (matVec Q f) (matVec Q g),
    ← l2Inner_matVec_revSym hν g f, l2Inner_comm]

/-- Exact `L^2(ν)` quadratic-form identity:
`∑_{y, z} ν(y) g(y) K(y, z) g(z) = ∑_x ν(x) (∑_y Q(x, y) g(y))^2`. -/
theorem revSymKernel_quadForm_eq {Q : α → α → ℝ} {ν : α → ℝ}
    (hν : ∀ y, 0 < ν y) (g : α → ℝ) :
    ∑ y : α, ∑ z : α, ν y * g y * revSymKernel Q ν y z * g z =
      ∑ x : α, ν x * (∑ y : α, Q x y * g y) ^ 2 := by
  have hlhs : ∑ y : α, ∑ z : α, ν y * g y * revSymKernel Q ν y z * g z =
      l2Inner ν g (matVec (revSymKernel Q ν) g) :=
    Finset.sum_congr rfl fun y _ => by
      unfold matVec; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hlhs, l2Inner_matVec_revSym hν g g, l2Inner_self_eq_l2NormSq]
  rfl

theorem revSymKernel_quadForm_nonneg {Q : α → α → ℝ} {ν : α → ℝ}
    (hν : ∀ y, 0 < ν y) (g : α → ℝ) :
    0 ≤ ∑ y : α, ∑ z : α, ν y * g y * revSymKernel Q ν y z * g z := by
  rw [revSymKernel_quadForm_eq hν g]; exact l2NormSq_nonneg fun x => (hν x).le

/-- Pointwise Jensen/Cauchy-Schwarz inequality for a stochastic row. -/
lemma stoch_row_sq_le {Q : α → α → ℝ} (hq : ∀ x y, 0 ≤ Q x y)
    (hrow : ∀ x, ∑ y : α, Q x y = 1) (g : α → ℝ) (x : α) :
    (∑ y : α, Q x y * g y) ^ 2 ≤ ∑ y : α, Q x y * g y ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun y => Real.sqrt (Q x y)) (fun y => Real.sqrt (Q x y) * g y)
  have hl : ∑ y : α, Real.sqrt (Q x y) * (Real.sqrt (Q x y) * g y) = ∑ y : α, Q x y * g y :=
    Finset.sum_congr rfl fun y _ => by rw [← mul_assoc, Real.mul_self_sqrt (hq x y)]
  have hr1 : ∑ y : α, Real.sqrt (Q x y) ^ 2 = 1 := by
    calc ∑ y : α, Real.sqrt (Q x y) ^ 2 = ∑ y : α, Q x y :=
            Finset.sum_congr rfl fun y _ => Real.sq_sqrt (hq x y)
      _ = 1 := hrow x
  have hr2 : ∑ y : α, (Real.sqrt (Q x y) * g y) ^ 2 = ∑ y : α, Q x y * g y ^ 2 :=
    Finset.sum_congr rfl fun y _ => by rw [mul_pow, Real.sq_sqrt (hq x y)]
  rw [hl, hr1, hr2, one_mul] at hcs; exact hcs

/-- `L^2(ν)` contraction of any `ν`-stationary stochastic kernel `Q`. -/
theorem l2NormSq_matVec_le {Q : α → α → ℝ} {ν : α → ℝ}
    (h : IsStationaryChain Q ν) (g : α → ℝ) :
    l2NormSq ν (matVec Q g) ≤ l2NormSq ν g := by
  unfold l2NormSq matVec
  calc ∑ x : α, ν x * (∑ y : α, Q x y * g y) ^ 2
      ≤ ∑ x : α, ν x * ∑ y : α, Q x y * g y ^ 2 :=
          Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (stoch_row_sq_le h.q_nonneg h.q_row_sum g x) (h.nu_pos x).le
    _ = ∑ x : α, ∑ y : α, ν x * Q x y * g y ^ 2 :=
          Finset.sum_congr rfl fun x _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ y : α, ∑ x : α, ν x * Q x y * g y ^ 2 := Finset.sum_comm
    _ = ∑ y : α, (∑ x : α, ν x * Q x y) * g y ^ 2 :=
          Finset.sum_congr rfl fun y _ => (Finset.sum_mul ..).symm
    _ = ∑ y : α, ν y * g y ^ 2 := by simp_rw [h.nu_stat]

/-- Spectral contraction of `K = Q^* Q`: `∑_y ν(y) (K g)(y) g(y) ≤ ∑_y ν(y) g(y)^2`. -/
theorem revSymKernel_spectral_contraction {Q : α → α → ℝ} {ν : α → ℝ}
    (h : IsStationaryChain Q ν) (g : α → ℝ) :
    ∑ y : α, ν y * (∑ z : α, revSymKernel Q ν y z * g z) * g y ≤
      ∑ y : α, ν y * g y ^ 2 := by
  have heq : ∑ y : α, ν y * (∑ z : α, revSymKernel Q ν y z * g z) * g y =
      ∑ y : α, ∑ z : α, ν y * g y * revSymKernel Q ν y z * g z :=
    Finset.sum_congr rfl fun y _ => by
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [heq, revSymKernel_quadForm_eq h.nu_pos g]
  exact l2NormSq_matVec_le h g

/-- Dirichlet-form identity for any `ν`-reversible stochastic kernel `K`. -/
theorem reversible_dirichlet_eq {K : α → α → ℝ} {ν : α → ℝ}
    (hrow : ∀ y, ∑ z : α, K y z = 1)
    (hdb : ∀ y z, ν y * K y z = ν z * K z y) (g : α → ℝ) :
    l2NormSq ν g - l2Inner ν (matVec K g) g =
      (1 / 2 : ℝ) * ∑ y : α, ∑ z : α, ν y * K y z * (g y - g z) ^ 2 := by
  have h1 : ∑ y : α, ∑ z : α, ν y * K y z * g y ^ 2 = l2NormSq ν g :=
    Finset.sum_congr rfl fun y _ => by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hrow y, mul_one]
  have h2 : ∑ y : α, ∑ z : α, ν y * K y z * g z ^ 2 = l2NormSq ν g := by
    calc ∑ y : α, ∑ z : α, ν y * K y z * g z ^ 2
        = ∑ y : α, ∑ z : α, ν z * K z y * g z ^ 2 :=
            Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by rw [hdb y z]
      _ = ∑ z : α, ∑ y : α, ν z * K z y * g z ^ 2 := Finset.sum_comm
      _ = l2NormSq ν g := h1
  have h3 : ∑ y : α, ∑ z : α, ν y * K y z * (g y * g z) = l2Inner ν (matVec K g) g :=
    Finset.sum_congr rfl fun y _ => by
      unfold matVec; rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hpt : ∀ y z : α, ν y * K y z * (g y - g z) ^ 2 =
      ν y * K y z * g y ^ 2 - 2 * (ν y * K y z * (g y * g z)) + ν y * K y z * g z ^ 2 :=
    fun _ _ => by ring
  have hexp : ∑ y : α, ∑ z : α, ν y * K y z * (g y - g z) ^ 2 =
      (∑ y : α, ∑ z : α, ν y * K y z * g y ^ 2) -
        2 * (∑ y : α, ∑ z : α, ν y * K y z * (g y * g z)) +
        (∑ y : α, ∑ z : α, ν y * K y z * g z ^ 2) := by
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp, h1, h2, h3]; ring

/-- Strict spectral gap for any strictly positive `ν`-reversible stochastic kernel `K`. -/
theorem reversible_strict_gap_of_pos {K : α → α → ℝ} {ν : α → ℝ}
    (hν : ∀ y, 0 < ν y) (hK : ∀ y z, 0 < K y z)
    (hrow : ∀ y, ∑ z : α, K y z = 1)
    (hdb : ∀ y z, ν y * K y z = ν z * K z y)
    {g : α → ℝ} {y₀ z₀ : α} (hne : g y₀ ≠ g z₀) :
    l2Inner ν (matVec K g) g < l2NormSq ν g := by
  have hdir := reversible_dirichlet_eq hrow hdb g
  have hpos : 0 < ∑ y : α, ∑ z : α, ν y * K y z * (g y - g z) ^ 2 :=
    Finset.sum_pos' (fun y _ => Finset.sum_nonneg fun z _ =>
      mul_nonneg (mul_nonneg (hν y).le (hK y z).le) (sq_nonneg _))
      ⟨y₀, Finset.mem_univ _, Finset.sum_pos' (fun z _ =>
        mul_nonneg (mul_nonneg (hν y₀).le (hK y₀ z).le) (sq_nonneg _))
        ⟨z₀, Finset.mem_univ _,
          mul_pos (mul_pos (hν y₀) (hK y₀ z₀)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))⟩⟩
  linarith

/-- Doeblin minorisation spectral gap: if `δ * ν(z) ≤ K(y, z)` for all `y, z`, then
`⟨K g, g⟩_ν ≤ (1 - δ) ‖g‖_ν^2` for every mean-zero `g`. -/
theorem reversible_doeblin_gap {K : α → α → ℝ} {ν : α → ℝ} {δ : ℝ}
    (hν_sum : ∑ x : α, ν x = 1)
    (hrow : ∀ y, ∑ z : α, K y z = 1)
    (hdb : ∀ y z, ν y * K y z = ν z * K z y)
    (hmin : ∀ y z, δ * ν z ≤ K y z) (hν_nn : ∀ y, 0 ≤ ν y)
    {g : α → ℝ} (hmean : l2Mean ν g = 0) :
    l2Inner ν (matVec K g) g ≤ (1 - δ) * l2NormSq ν g := by
  have hdir := reversible_dirichlet_eq hrow hdb g
  have hrank : ∑ y : α, ∑ z : α, ν y * ν z * (g y - g z) ^ 2 = 2 * l2NormSq ν g := by
    have hpt : ∀ y z : α, ν y * ν z * (g y - g z) ^ 2 =
        ν y * g y ^ 2 * ν z - 2 * ((ν y * g y) * (ν z * g z)) + ν y * (ν z * g z ^ 2) :=
      fun _ _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hν_sum, mul_one, one_mul]
    rw [show ∑ y : α, ν y * g y = 0 from hmean]; unfold l2NormSq; ring
  have hle : δ * ∑ y : α, ∑ z : α, ν y * ν z * (g y - g z) ^ 2 ≤
      ∑ y : α, ∑ z : α, ν y * K y z * (g y - g z) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun z _ => by
        have hsq := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hmin y z) (hν_nn y)) (sq_nonneg (g y - g z))
        linarith
  rw [hrank] at hle; linarith

/-- Exact `L^2(ν)` return-ratio point-variance identity:
`∑_x ν(x) (Q^*(y, x) / ν(x) - 1)^2 = K(y, y) / ν(y) - 1`. -/
theorem revSymKernel_point_variance_eq {Q : α → α → ℝ} {ν : α → ℝ}
    (h : IsStationaryChain Q ν) (y : α) :
    ∑ x : α, ν x * (adjKernel Q ν y x / ν x - 1) ^ 2 =
      revSymKernel Q ν y y / ν y - 1 := by
  have hpt : ∀ x : α, ν x * (adjKernel Q ν y x / ν x - 1) ^ 2 =
      (adjKernel Q ν y x * Q x y) / ν y - 2 * adjKernel Q ν y x + ν x := fun x => by
    unfold adjKernel; field_simp [(h.nu_pos x).ne', (h.nu_pos y).ne']; ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum]
  rw [adjKernel_row_sum h y, h.nu_sum]; unfold revSymKernel matMul; ring

/-- Exact diagonal lower bound `ν(y) ≤ K(y, y)` for `K = Q^* Q`. -/
theorem revSymKernel_diag_ge_nu {Q : α → α → ℝ} {ν : α → ℝ}
    (h : IsStationaryChain Q ν) (y : α) : ν y ≤ revSymKernel Q ν y y := by
  have hnn : 0 ≤ revSymKernel Q ν y y / ν y - 1 := by
    rw [← revSymKernel_point_variance_eq h y]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (h.nu_pos x).le (sq_nonneg _)
  exact (one_le_div (h.nu_pos y)).mp (by linarith)

/-! ## 4. Exact Forward & Backward Cheeger Conductance Symmetry -/

/-- Exact stationary edge-flow symmetry `F_{Q^*}(S) = F_Q(S)` for every subset `S`. -/
theorem edgeFlow_adjKernel_eq [DecidableEq α] {Q : α → α → ℝ} {ν : α → ℝ}
    (h : IsStationaryChain Q ν) (S : Finset α) :
    edgeFlow (adjKernel Q ν) ν S = edgeFlow Q ν S := by
  have hswap : edgeFlow (adjKernel Q ν) ν S = ∑ x ∈ Sᶜ, ∑ y ∈ S, ν x * Q x y := by
    unfold edgeFlow; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      adjKernel_mul_nu h.nu_pos y x
  have hstat_sum : ∑ y ∈ S, ν y =
      (∑ x ∈ S, ∑ y ∈ S, ν x * Q x y) + ∑ x ∈ Sᶜ, ∑ y ∈ S, ν x * Q x y := by
    calc ∑ y ∈ S, ν y
        = ∑ y ∈ S, ∑ x : α, ν x * Q x y := Finset.sum_congr rfl fun y _ => (h.nu_stat y).symm
      _ = ∑ x : α, ∑ y ∈ S, ν x * Q x y := Finset.sum_comm
      _ = (∑ x ∈ S, ∑ y ∈ S, ν x * Q x y) + ∑ x ∈ Sᶜ, ∑ y ∈ S, ν x * Q x y := by
            rw [← Finset.sum_add_sum_compl S]
  have hrow_sum : ∑ x ∈ S, ν x =
      (∑ x ∈ S, ∑ y ∈ S, ν x * Q x y) + ∑ x ∈ S, ∑ y ∈ Sᶜ, ν x * Q x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl,
      ← Finset.mul_sum, h.q_row_sum x, mul_one]
  rw [hswap]; unfold edgeFlow; linarith

/-- Exact Cheeger conductance symmetry `Φ_{Q^*}(S) = Φ_Q(S)` for every subset `S`. -/
theorem cheeger_symmetry [DecidableEq α] {Q : α → α → ℝ} {ν : α → ℝ}
    (h : IsStationaryChain Q ν) (S : Finset α) :
    cheegerRatio (adjKernel Q ν) ν S = cheegerRatio Q ν S := by
  unfold cheegerRatio; rw [edgeFlow_adjKernel_eq h S]

theorem edgeFlow_compl_eq [DecidableEq α] {Q : α → α → ℝ} {ν : α → ℝ}
    (h : IsStationaryChain Q ν) (S : Finset α) :
    edgeFlow Q ν Sᶜ = edgeFlow Q ν S := by
  rw [← edgeFlow_adjKernel_eq h S]; unfold edgeFlow; rw [compl_compl, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    (adjKernel_mul_nu h.nu_pos x y).symm

theorem cheegerRatio_bounds [DecidableEq α] {Q : α → α → ℝ} {ν : α → ℝ}
    (h : IsStationaryChain Q ν) {S : Finset α} (hS : S.Nonempty) :
    0 ≤ cheegerRatio Q ν S ∧ cheegerRatio Q ν S ≤ 1 := by
  have hmass_pos : 0 < setMass ν S := Finset.sum_pos (fun x _ => h.nu_pos x) hS
  have hflow_nn : 0 ≤ edgeFlow Q ν S := Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => mul_nonneg (h.nu_pos x).le (h.q_nonneg x y)
  have hflow_le : edgeFlow Q ν S ≤ setMass ν S :=
    Finset.sum_le_sum fun x _ => by
      calc ∑ y ∈ Sᶜ, ν x * Q x y
          ≤ ∑ y : α, ν x * Q x y :=
              Finset.sum_le_univ_sum_of_nonneg fun y => mul_nonneg (h.nu_pos x).le (h.q_nonneg x y)
        _ = ν x * ∑ y : α, Q x y := (Finset.mul_sum ..).symm
        _ = ν x := by rw [h.q_row_sum x, mul_one]
  exact ⟨div_nonneg hflow_nn hmass_pos.le, (div_le_one hmass_pos).mpr hflow_le⟩

/-! ## 5. Fibre-Compression Factorisation & Disjoint-Fibre Degeneracy (`gap_K = 0`) -/

/-- Fibre-compression factorisation: if `Q(x, y) = Qtilde(π(x), y)`, then the `L^2(ν)` quadratic
form of `K = Q^* Q` compresses exactly to the coarse `β`-indexed sum. -/
theorem fibre_factor_quadForm_eq {β : Type*} [Fintype β] [DecidableEq β]
    {Q : α → α → ℝ} {ν : α → ℝ} (hν : ∀ y, 0 < ν y)
    (π : α → β) (Qtilde : β → α → ℝ) (hfac : ∀ x y, Q x y = Qtilde (π x) y) (g : α → ℝ) :
    ∑ y : α, ∑ z : α, ν y * g y * revSymKernel Q ν y z * g z =
      ∑ b : β, fibreMass ν π b * (∑ y : α, Qtilde b y * g y) ^ 2 := by
  rw [revSymKernel_quadForm_eq hν g]
  have hrew : ∑ x : α, ν x * (∑ y : α, Q x y * g y) ^ 2 =
      ∑ x : α, ν x * (∑ y : α, Qtilde (π x) y * g y) ^ 2 :=
    Finset.sum_congr rfl fun x _ => by simp_rw [hfac]
  rw [hrew, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := π) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold fibreMass; rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]

/-- Disjoint output fibres force `K = Q^* Q` to be strictly block-diagonal in `τ`. -/
theorem revSymKernel_block_zero_of_disjoint_output {β : Type*}
    {Q : α → α → ℝ} {ν : α → ℝ} (τ : α → β)
    (hdisj : ∀ x y z, Q x y ≠ 0 → Q x z ≠ 0 → τ y = τ z)
    {y z : α} (hne : τ y ≠ τ z) : revSymKernel Q ν y z = 0 := by
  unfold revSymKernel matMul adjKernel
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hxy : Q x y = 0
  · simp [hxy]
  · have hxz : Q x z = 0 := by by_contra hnz; exact hne (hdisj x y z hxy hnz)
    simp [hxz]

/-- Every block-diagonal row-stochastic kernel `K` preserves each block indicator `1_{τ = b}`. -/
theorem block_diag_preserves_indicator {β : Type*} [DecidableEq β]
    {K : α → α → ℝ} (hrow : ∀ y, ∑ z : α, K y z = 1) (τ : α → β)
    (hblk : ∀ y z, τ y ≠ τ z → K y z = 0) (b : β) (y : α) :
    matVec K (blockInd τ b) y = blockInd τ b y := by
  unfold matVec blockInd
  by_cases hy : τ y = b
  · simp only [hy, ↓reduceIte]
    calc ∑ z : α, K y z * (if τ z = b then 1 else 0)
        = ∑ z : α, K y z := Finset.sum_congr rfl fun z _ => by
            by_cases hz : τ z = b
            · simp [hz]
            · simp [hz, hblk y z (by rw [hy]; exact Ne.symm hz)]
      _ = 1 := hrow y
  · simp only [hy, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : τ z = b
    · simp [hz, hblk y z (by rw [hz]; exact hy)]
    · simp [hz]

/-- Disjoint output fibres force `K = Q^* Q` to admit a non-zero, mean-zero eigenfunction with
exact eigenvalue `1` (`gap_K = 0` identically). -/
theorem disjoint_output_fibre_gap_zero {β : Type*} [DecidableEq α] [DecidableEq β]
    {Q : α → α → ℝ} {ν : α → ℝ} (h : IsStationaryChain Q ν) (τ : α → β)
    (hdisj : ∀ x y z, Q x y ≠ 0 → Q x z ≠ 0 → τ y = τ z)
    {b₁ b₂ : β} (hbne : b₁ ≠ b₂) {y₁ y₂ : α} (hy₁ : τ y₁ = b₁) (hy₂ : τ y₂ = b₂) :
    let g : α → ℝ := fun y => blockInd τ b₁ y - fibreMass ν τ b₁
    l2Mean ν g = 0 ∧ 0 < l2NormSq ν g ∧
    (∀ y, matVec (revSymKernel Q ν) g y = g y) ∧
    l2Inner ν (matVec (revSymKernel Q ν) g) g = l2NormSq ν g := by
  intro g
  have hK := revSymKernel_isStationaryChain h
  have hblk : ∀ y z, τ y ≠ τ z → revSymKernel Q ν y z = 0 :=
    fun _ _ hne => revSymKernel_block_zero_of_disjoint_output τ hdisj hne
  have hmean_ind : l2Mean ν (blockInd τ b₁) = fibreMass ν τ b₁ := by
    unfold l2Mean blockInd fibreMass; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  have hmean : l2Mean ν g = 0 := by
    unfold l2Mean
    have hpt : ∀ y : α, ν y * g y = ν y * blockInd τ b₁ y - fibreMass ν τ b₁ * ν y :=
      fun _ => by dsimp only [g]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, h.nu_sum, mul_one]
    exact sub_eq_zero.mpr hmean_ind
  have hgy₁_ne : g y₁ ≠ 0 := by
    have hfm_lt1 : fibreMass ν τ b₁ < 1 := by
      have hpos2 : 0 < ν y₂ := h.nu_pos y₂
      have hnotmem : y₂ ∉ Finset.univ.filter (fun y => τ y = b₁) := by simp [hy₂, hbne.symm]
      have hsub : ν y₂ + fibreMass ν τ b₁ ≤ ∑ y : α, ν y := by
        unfold fibreMass; rw [← Finset.sum_insert hnotmem]
        exact Finset.sum_le_univ_sum_of_nonneg fun y => (h.nu_pos y).le
      linarith [h.nu_sum]
    dsimp only [g, blockInd]; simp only [hy₁, ↓reduceIte]; linarith
  have heig : ∀ y, matVec (revSymKernel Q ν) g y = g y := fun y => by
    unfold matVec
    have hpt : ∀ z : α, revSymKernel Q ν y z * g z =
        revSymKernel Q ν y z * blockInd τ b₁ z - fibreMass ν τ b₁ * revSymKernel Q ν y z :=
      fun _ => by dsimp only [g]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hK.q_row_sum y, mul_one]
    exact congrArg (· - fibreMass ν τ b₁)
      (block_diag_preserves_indicator hK.q_row_sum τ hblk b₁ y)
  have hquad : l2Inner ν (matVec (revSymKernel Q ν) g) g = l2NormSq ν g := by
    rw [show matVec (revSymKernel Q ν) g = g from funext heig]
    exact l2Inner_self_eq_l2NormSq ν g
  exact ⟨hmean, l2NormSq_pos_of_ne_zero h.nu_pos hgy₁_ne, heig, hquad⟩

/-- Special case: a block-diagonal kernel `π x ≠ π y → Q x y = 0` has `gap_K = 0`. -/
theorem block_diag_gap_zero {β : Type*} [DecidableEq α] [DecidableEq β]
    {Q : α → α → ℝ} {ν : α → ℝ} (h : IsStationaryChain Q ν) (π : α → β)
    (hblk : ∀ x y, π x ≠ π y → Q x y = 0)
    {b₁ b₂ : β} (hbne : b₁ ≠ b₂) {y₁ y₂ : α} (hy₁ : π y₁ = b₁) (hy₂ : π y₂ = b₂) :
    ∃ g : α → ℝ, l2Mean ν g = 0 ∧ 0 < l2NormSq ν g ∧
      (∀ y, matVec (revSymKernel Q ν) g y = g y) ∧
      l2Inner ν (matVec (revSymKernel Q ν) g) g = l2NormSq ν g := by
  have hdisj : ∀ x y z, Q x y ≠ 0 → Q x z ≠ 0 → π y = π z := fun x y z hxy hxz => by
    have h1 : π x = π y := by by_contra hne; exact hxy (hblk x y hne)
    have h2 : π x = π z := by by_contra hne; exact hxz (hblk x z hne)
    exact h1.symm.trans h2
  exact ⟨fun y => blockInd π b₁ y - fibreMass ν π b₁,
    disjoint_output_fibre_gap_zero h π hdisj hbne hy₁ hy₂⟩

end BasicAlgebra

end CollatzAnalytic.KrasikovReversibleStationaryChainCheegerBase

/- APAF Bioinformatics | KrasikovReversibleStationaryChainCheegerBase.lean | Approved | 2026-12-27 -/
