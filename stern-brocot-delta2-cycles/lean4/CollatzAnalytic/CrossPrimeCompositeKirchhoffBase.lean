/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Totient
import CollatzAnalytic.PeriodicKirchhoffMultiplierBase

/-!
# Cross-Prime Composite-Modulus Kirchhoff Collapse & Uniform Mod-`q` Equilibrium

Extends `#625` and `#630` to composite moduli `p^r * q` with `gcd(q, 2p) = 1` unconditionally
(`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides):

1. **Affine Mod-`q` Dynamics & 4-Step Commutator:** On `ZMod q`, the backward Syracuse step
   `τ_a(v) = p⁻¹ (2^a v - c)` is bijective and satisfies
   `(τ_1⁻¹ ∘ τ_2 ∘ τ_1 ∘ τ_2⁻¹)(v) = v - p⁻¹ c`.
2. **Joint Operator `crossPrimeKirchhoffOp` & `r`-Step `Π_q` Collapse:** For every `p ≥ 3`,
   `r ≥ 1`, `gcd(q, 2p) = 1`, `p ∤ c`, and `s > 0`, `(K_{p, r; q}^{(c)}(s))^[r]` factors
   completely through the `q`-dimensional marginal projector `Π_q` (rank `≤ q`, independent of `r`).
3. **Exact Intertwining & Double Stochasticity:** Proves `Π_q ∘ K = Q ∘ Π_q` with
   `reducedModQKirchhoffOp` doubly stochastic at `s = 1`, and proves `(u, v) ↦ h_{p, r}^{(c, 1)}(u)`
   is an exact joint fixed weight.
4. **Unique Uniform Mod-`q` Fixed Space vs. Foil-3 Split:** By the finite-set maximum
   principle on `ZMod q` and the 4-step commutator, when `IsUnit (c : ZMod q)` (`q ≥ 3`) every
   joint fixed point is a scalar multiple of `(u, v) ↦ h_{p, r}^{(c, 1)}(u)`, whereas when
   `(c : ZMod q) = 0` (`q ≥ 3`) the indicators `1_{v = 0}` and `1_{v ≠ 0}` split into two
   independent fixed points.
-/

namespace CollatzAnalytic.CrossPrimeCompositeKirchhoffBase

open scoped BigOperators
open CollatzAnalytic.GeneralPrimeKirchhoffOperatorBase
open CollatzAnalytic.SyracuseStepAlgebraBase
open CollatzAnalytic.PeriodicKirchhoffMultiplierBase

/-! ## 1. Affine Mod-`q` Bijections & 4-Step Commutator -/

/-- Inverse of `p` in `ZMod q` when `Nat.Coprime p q`. -/
def modQPInv (p q : ℕ) (hpq : Nat.Coprime p q) : ZMod q :=
  ↑((ZMod.unitOfCoprime p hpq)⁻¹)

/-- Inverse of `2^a` in `ZMod q` when `Nat.Coprime 2 q`. -/
def modQTwoPowInv (q a : ℕ) (h2q : Nat.Coprime 2 q) : ZMod q :=
  ↑(((ZMod.unitOfCoprime 2 h2q) ^ a)⁻¹)

/-- Affine backward step `τ_a(v) = p⁻¹ (2^a v - c)` on `ZMod q`. -/
def modQBackwardStep (p q : ℕ) (hpq : Nat.Coprime p q) (c : ℤ) (a : ℕ) (v : ZMod q) : ZMod q :=
  modQPInv p q hpq * ((2 : ZMod q) ^ a * v - (c : ZMod q))

/-- Inverse affine forward step `τ_a⁻¹(w) = 2^(-a) (p w + c)` on `ZMod q`. -/
def modQForwardStep (p q : ℕ) (h2q : Nat.Coprime 2 q) (c : ℤ) (a : ℕ) (w : ZMod q) : ZMod q :=
  modQTwoPowInv q a h2q * ((p : ZMod q) * w + (c : ZMod q))

private lemma modQP_mul_inv (p q : ℕ) (hpq : Nat.Coprime p q) :
    (p : ZMod q) * modQPInv p q hpq = 1 := by
  unfold modQPInv
  simp [ZMod.coe_unitOfCoprime]

private lemma modQPInv_mul_p (p q : ℕ) (hpq : Nat.Coprime p q) :
    modQPInv p q hpq * (p : ZMod q) = 1 := by
  rw [mul_comm, modQP_mul_inv]

private lemma modQTwoPow_mul_inv (q a : ℕ) (h2q : Nat.Coprime 2 q) :
    (2 : ZMod q) ^ a * modQTwoPowInv q a h2q = 1 := by
  unfold modQTwoPowInv
  rw [show (2 : ZMod q) = ((ZMod.unitOfCoprime 2 h2q : (ZMod q)ˣ) : ZMod q) by
    simp [ZMod.coe_unitOfCoprime], ← Units.val_pow_eq_pow_val, ← Units.val_mul,
    mul_inv_cancel, Units.val_one]

private lemma modQTwoPowInv_mul (q a : ℕ) (h2q : Nat.Coprime 2 q) :
    modQTwoPowInv q a h2q * (2 : ZMod q) ^ a = 1 := by
  rw [mul_comm, modQTwoPow_mul_inv]

lemma modQBackwardStep_forward_cancel (p q : ℕ) (hpq : Nat.Coprime p q) (h2q : Nat.Coprime 2 q)
    (c : ℤ) (a : ℕ) (w : ZMod q) :
    modQBackwardStep p q hpq c a (modQForwardStep p q h2q c a w) = w := by
  unfold modQBackwardStep modQForwardStep
  have h2 := modQTwoPow_mul_inv q a h2q
  have hp := modQPInv_mul_p p q hpq
  calc modQPInv p q hpq * ((2 : ZMod q) ^ a * (modQTwoPowInv q a h2q * ((p : ZMod q) * w + (c : ZMod q))) - (c : ZMod q))
      = modQPInv p q hpq * (((2 : ZMod q) ^ a * modQTwoPowInv q a h2q) * ((p : ZMod q) * w + (c : ZMod q)) - (c : ZMod q)) := by
          ring
    _ = (modQPInv p q hpq * (p : ZMod q)) * w := by rw [h2]; ring
    _ = w := by rw [hp, one_mul]

lemma modQForwardStep_backward_cancel (p q : ℕ) (hpq : Nat.Coprime p q) (h2q : Nat.Coprime 2 q)
    (c : ℤ) (a : ℕ) (v : ZMod q) :
    modQForwardStep p q h2q c a (modQBackwardStep p q hpq c a v) = v := by
  unfold modQForwardStep modQBackwardStep
  have hp := modQP_mul_inv p q hpq
  have h2 := modQTwoPowInv_mul q a h2q
  calc modQTwoPowInv q a h2q * ((p : ZMod q) * (modQPInv p q hpq * ((2 : ZMod q) ^ a * v - (c : ZMod q))) + (c : ZMod q))
      = modQTwoPowInv q a h2q * (((p : ZMod q) * modQPInv p q hpq) * ((2 : ZMod q) ^ a * v - (c : ZMod q)) + (c : ZMod q)) := by
          ring
    _ = (modQTwoPowInv q a h2q * (2 : ZMod q) ^ a) * v := by rw [hp]; ring
    _ = v := by rw [h2, one_mul]

lemma modQBackwardStep_bijective (p q : ℕ) (hpq : Nat.Coprime p q) (h2q : Nat.Coprime 2 q)
    (c : ℤ) (a : ℕ) :
    Function.Bijective (modQBackwardStep p q hpq c a) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨modQForwardStep p q h2q c a,
      modQForwardStep_backward_cancel p q hpq h2q c a,
      modQBackwardStep_forward_cancel p q hpq h2q c a⟩

/-- **4-Step Commutator Translation Law:**
`(τ_1⁻¹ ∘ τ_2 ∘ τ_1 ∘ τ_2⁻¹)(v) = v - p⁻¹ c` in `ZMod q`. -/
theorem modQ_four_step_commutator (p q : ℕ) (hpq : Nat.Coprime p q) (h2q : Nat.Coprime 2 q)
    (c : ℤ) (v : ZMod q) :
    modQForwardStep p q h2q c 1
      (modQBackwardStep p q hpq c 2
        (modQBackwardStep p q hpq c 1
          (modQForwardStep p q h2q c 2 v))) =
      v - modQPInv p q hpq * (c : ZMod q) := by
  have hp1 : (p : ZMod q) * modQPInv p q hpq = 1 := modQP_mul_inv p q hpq
  have hp2 : modQPInv p q hpq * (p : ZMod q) = 1 := modQPInv_mul_p p q hpq
  have h21 : modQTwoPowInv q 1 h2q * (2 : ZMod q) = 1 := by
    simpa [pow_one] using modQTwoPowInv_mul q 1 h2q
  have h22 : (4 : ZMod q) * modQTwoPowInv q 2 h2q = 1 := by
    simpa [show (2 : ZMod q) ^ 2 = 4 by norm_num] using modQTwoPow_mul_inv q 2 h2q
  have hstep1 : modQBackwardStep p q hpq c 1 (modQForwardStep p q h2q c 2 v) =
      modQTwoPowInv q 1 h2q * (v - modQPInv p q hpq * (c : ZMod q)) := by
    unfold modQBackwardStep modQForwardStep
    have h4 : (2 : ZMod q) ^ 2 = 4 := by norm_num
    have h2 : (2 : ZMod q) ^ 1 = 2 := pow_one _
    have hmul : (2 : ZMod q) * modQTwoPowInv q 2 h2q = modQTwoPowInv q 1 h2q := by
      have := congrArg (fun x => x * (2 : ZMod q) * modQTwoPowInv q 2 h2q) h21
      calc (2 : ZMod q) * modQTwoPowInv q 2 h2q
          = (modQTwoPowInv q 1 h2q * (2 : ZMod q)) * ((2 : ZMod q) * modQTwoPowInv q 2 h2q) := by
              rw [h21, one_mul]
        _ = modQTwoPowInv q 1 h2q * ((4 : ZMod q) * modQTwoPowInv q 2 h2q) := by ring
        _ = modQTwoPowInv q 1 h2q := by rw [h22, mul_one]
    rw [h2]
    calc modQPInv p q hpq * (2 * (modQTwoPowInv q 2 h2q * ((p : ZMod q) * v + (c : ZMod q))) - (c : ZMod q))
        = modQPInv p q hpq * ((2 * modQTwoPowInv q 2 h2q) * ((p : ZMod q) * v + (c : ZMod q)) - (c : ZMod q)) := by ring
      _ = modQPInv p q hpq * (modQTwoPowInv q 1 h2q * ((p : ZMod q) * v + (c : ZMod q)) - (c : ZMod q)) := by rw [hmul]
      _ = modQTwoPowInv q 1 h2q * (modQPInv p q hpq * (p : ZMod q)) * v +
          modQTwoPowInv q 1 h2q * modQPInv p q hpq * (c : ZMod q) -
          (modQTwoPowInv q 1 h2q * 2) * (modQPInv p q hpq * (c : ZMod q)) := by rw [h21]; ring
      _ = modQTwoPowInv q 1 h2q * (v - modQPInv p q hpq * (c : ZMod q)) := by rw [hp2]; ring
  rw [hstep1]
  unfold modQForwardStep modQBackwardStep
  rw [show (2 : ZMod q) ^ 2 = 4 by norm_num]
  have h2m : (4 : ZMod q) * modQTwoPowInv q 1 h2q = 2 := by
    calc (4 : ZMod q) * modQTwoPowInv q 1 h2q = 2 * (modQTwoPowInv q 1 h2q * 2) := by ring
      _ = 2 := by rw [h21, mul_one]
  calc modQTwoPowInv q 1 h2q * ((p : ZMod q) * (modQPInv p q hpq *
        (4 * (modQTwoPowInv q 1 h2q * (v - modQPInv p q hpq * (c : ZMod q))) - (c : ZMod q))) + (c : ZMod q))
      = modQTwoPowInv q 1 h2q * (((p : ZMod q) * modQPInv p q hpq) *
        ((4 * modQTwoPowInv q 1 h2q) * (v - modQPInv p q hpq * (c : ZMod q)) - (c : ZMod q)) + (c : ZMod q)) := by ring
    _ = (modQTwoPowInv q 1 h2q * 2) * (v - modQPInv p q hpq * (c : ZMod q)) := by rw [hp1, h2m]; ring
    _ = v - modQPInv p q hpq * (c : ZMod q) := by rw [h21, one_mul]

/-! ## 2. Joint Cross-Prime Operator, `r`-Step `Π_q` Collapse, & Intertwining -/

/-- Joint period `((p - 1) * p ^ r) * Nat.totient q` ensuring `2^L ≡ 1` mod both `p^(r+1)` and `q`. -/
def crossPrimeJointPeriod (p q r : ℕ) : ℕ :=
  ((p - 1) * p ^ r) * Nat.totient q

/-- Parametric-period joint cross-prime Kirchhoff operator on `f : ℕ → ZMod q → ℝ`. -/
noncomputable def crossPrimeKirchhoffOpL (p q : ℕ) (hpq : Nat.Coprime p q) (c : ℤ) (s : ℝ)
    (L r : ℕ) (f : ℕ → ZMod q → ℝ) (u : ℕ) (v : ZMod q) : ℝ :=
  ∑ a ∈ Finset.Icc 1 L,
    primeStepWeight p s L a *
      primeSingleExpOp p c r a (fun u' => f u' (modQBackwardStep p q hpq c a v)) u

/-- Canonical joint cross-prime Kirchhoff operator `K_{p, r; q}^{(c)}(s)`. -/
noncomputable abbrev crossPrimeKirchhoffOp (p q : ℕ) (hpq : Nat.Coprime p q) (c : ℤ) (s : ℝ)
    (r : ℕ) : (ℕ → ZMod q → ℝ) → ℕ → ZMod q → ℝ :=
  crossPrimeKirchhoffOpL p q hpq c s (crossPrimeJointPeriod p q r) r

/-- Marginal `p`-adic projection `(Π_q f)(u, v) = primeCoprimeMean p r (f · v)`. -/
noncomputable def crossPrimeModQProj (p q r : ℕ) (f : ℕ → ZMod q → ℝ) (_u : ℕ) (v : ZMod q) : ℝ :=
  primeCoprimeMean p r (fun u' => f u' v)

/-- Reduced `q × q` affine Markov operator `Q_{p, q}^{(c)}(s)` on `ZMod q`. -/
noncomputable def reducedModQKirchhoffOp (p q : ℕ) (hpq : Nat.Coprime p q) (c : ℤ) (s : ℝ)
    (g : ZMod q → ℝ) (v : ZMod q) : ℝ :=
  (1 / (p : ℝ)) * ∑ a ∈ Finset.Icc 1 (Nat.totient q),
    primeStepWeight p s (Nat.totient q) a * g (modQBackwardStep p q hpq c a v)

private lemma primeFibreAvg_crossPrimeL {p q : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hpq : Nat.Coprime p q) {c : ℤ} {s : ℝ} {L r : ℕ} (hr : 2 ≤ r)
    (f : ℕ → ZMod q → ℝ) (u : ℕ) (v : ZMod q) :
    primeFibreAvg p r (fun u' => crossPrimeKirchhoffOpL p q hpq c s L r f u' v) u =
      crossPrimeKirchhoffOpL p q hpq c s L (r - 1)
        (fun u' v' => primeFibreAvg p r (fun w => f w v') u') u v := by
  unfold crossPrimeKirchhoffOpL primeFibreAvg
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have hsingle : (1 / (p : ℝ)) * ∑ j ∈ Finset.range p,
      primeSingleExpOp p c r a (fun u' => f u' (modQBackwardStep p q hpq c a v))
        (u % p ^ (r - 1) + j * p ^ (r - 1)) =
      primeSingleExpOp p c (r - 1) a
        (fun u' => primeFibreAvg p r (fun w => f w (modQBackwardStep p q hpq c a v)) u') u := by
    have h := primeFibreAvg_primeWeightedStepOp_eq hp hp2 (c := c) (A := a) hr
      (fun b => if b = a then (1 : ℝ) else 0) (fun u' => f u' (modQBackwardStep p q hpq c a v)) u
    have heq_op : ∀ m : ℕ, ∀ g : ℕ → ℝ,
        primeWeightedStepOp p c a m (fun b => if b = a then (1 : ℝ) else 0) g =
          primeSingleExpOp p c m a g := fun m g => funext fun z => by
      unfold primeWeightedStepOp
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb])
        (fun h => absurd (Finset.mem_Icc.mpr ⟨ha1, le_rfl⟩) h)]
      simp
    rw [heq_op, heq_op] at h
    exact h
  have hpull : (1 / (p : ℝ)) * ∑ j ∈ Finset.range p,
      primeStepWeight p s L a *
        primeSingleExpOp p c r a (fun u' => f u' (modQBackwardStep p q hpq c a v))
          (u % p ^ (r - 1) + j * p ^ (r - 1)) =
      primeStepWeight p s L a * ((1 / (p : ℝ)) * ∑ j ∈ Finset.range p,
        primeSingleExpOp p c r a (fun u' => f u' (modQBackwardStep p q hpq c a v))
          (u % p ^ (r - 1) + j * p ^ (r - 1))) := by
    rw [← Finset.mul_sum]; ring
  rw [hpull, hsingle]
  rfl

private lemma crossPrimeL_eq_of_fibreAvg {p q : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hpq : Nat.Coprime p q) {c : ℤ} {s : ℝ} {L r : ℕ} (hr : 2 ≤ r)
    (f : ℕ → ZMod q → ℝ) (u : ℕ) (v : ZMod q) :
    crossPrimeKirchhoffOpL p q hpq c s L r f u v =
      crossPrimeKirchhoffOpL p q hpq c s L r
        (fun u' v' => primeFibreAvg p r (fun w => f w v') u') u v := by
  unfold crossPrimeKirchhoffOpL
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have h := primeWeightedStepOp_eq_of_primeFibreAvg hp hp2 (c := c) (A := a) hr
    (fun b => if b = a then (1 : ℝ) else 0) (fun u' => f u' (modQBackwardStep p q hpq c a v)) u
  have heq_op : ∀ g : ℕ → ℝ,
      primeWeightedStepOp p c a r (fun b => if b = a then (1 : ℝ) else 0) g u =
        primeSingleExpOp p c r a g u := fun g => by
    unfold primeWeightedStepOp
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb])
      (fun h => absurd (Finset.mem_Icc.mpr ⟨ha1, le_rfl⟩) h)]
    simp
  rw [heq_op, heq_op] at h
  rw [h]

private lemma crossPrimeL_smul_indep {p q : ℕ} (hpq : Nat.Coprime p q) (c : ℤ) (s : ℝ)
    (L r : ℕ) (f : ℕ → ZMod q → ℝ) (u : ℕ) (v : ZMod q) :
    crossPrimeKirchhoffOpL p q hpq c s L r (fun u' v' => f u' v') u v =
      crossPrimeKirchhoffOpL p q hpq c s L r f u v := rfl

private lemma crossPrimeL_iterate_fibreAvg {p q : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hpq : Nat.Coprime p q) {c : ℤ} {s : ℝ} {L r : ℕ} (hr : 2 ≤ r) :
    ∀ k : ℕ, ∀ f : ℕ → ZMod q → ℝ, ∀ u : ℕ, ∀ v : ZMod q,
      primeFibreAvg p r (fun u' => ((crossPrimeKirchhoffOpL p q hpq c s L r)^[k] f) u' v) u =
        ((crossPrimeKirchhoffOpL p q hpq c s L (r - 1))^[k]
          (fun u' v' => primeFibreAvg p r (fun w => f w v') u')) u v
  | 0, _, _, _ => rfl
  | k + 1, f, u, v => by
      simp_rw [Function.iterate_succ_apply']
      rw [primeFibreAvg_crossPrimeL hp hp2 hpq hr]
      have hfn : (fun u' v' => primeFibreAvg p r
          (fun w => ((crossPrimeKirchhoffOpL p q hpq c s L r)^[k] f) w v') u') =
          (crossPrimeKirchhoffOpL p q hpq c s L (r - 1))^[k]
            (fun u' v' => primeFibreAvg p r (fun w => f w v') u') := by
        funext u' v'; exact crossPrimeL_iterate_fibreAvg hp hp2 hpq hr k f u' v'
      rw [hfn]

/-- **Universal `r`-Step Rank-`≤ q` `p`-Adic Fibre Collapse (`∀ L ≥ 1, ∀ m ≥ 1`).** -/
theorem crossPrimeKirchhoffOpL_iterate_collapse {p q : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hpq : Nat.Coprime p q) {c : ℤ} {s : ℝ} (hc : c % (p : ℤ) ≠ 0) (L : ℕ) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ f : ℕ → ZMod q → ℝ, ∀ u : ℕ, ∀ v : ZMod q,
      ((crossPrimeKirchhoffOpL p q hpq c s L m)^[m] f) u v =
        ((crossPrimeKirchhoffOpL p q hpq c s L m)^[m] (crossPrimeModQProj p q m f)) u v
  | 0, hm, _, _, _ => by omega
  | 1, _, f, u, v => by
      simp only [Function.iterate_one]
      unfold crossPrimeKirchhoffOpL crossPrimeModQProj
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have h := primeWeightedStepOp_one_eq_mul_mean hp hp2 (c := c) (A := a) hc
        (fun b => if b = a then (1 : ℝ) else 0) (fun u' => f u' (modQBackwardStep p q hpq c a v)) u
      have h1 := primeWeightedStepOp_one_eq_mul_mean hp hp2 (c := c) (A := a) hc
        (fun b => if b = a then (1 : ℝ) else 0)
        (fun _ => primeCoprimeMean p 1 (fun u' => f u' (modQBackwardStep p q hpq c a v))) u
      have heq_op : ∀ g : ℕ → ℝ,
          primeWeightedStepOp p c a 1 (fun b => if b = a then (1 : ℝ) else 0) g u =
            primeSingleExpOp p c 1 a g u := fun g => by
        unfold primeWeightedStepOp
        rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb])
          (fun h => absurd (Finset.mem_Icc.mpr ⟨ha1, le_rfl⟩) h)]
        simp
      have hmean_c : primeCoprimeMean p 1
          (fun _ => primeCoprimeMean p 1 (fun u' => f u' (modQBackwardStep p q hpq c a v))) =
          primeCoprimeMean p 1 (fun u' => f u' (modQBackwardStep p q hpq c a v)) := by
        unfold primeCoprimeMean
        have hne : ((primeCoprimeClasses p 1).card : ℝ) ≠ 0 := by
          rw [primeCoprimeClasses_card hp le_rfl]; simp only [Nat.sub_self, pow_zero, mul_one]
          exact_mod_cast (Nat.sub_pos_of_lt hp.one_lt).ne'
        simp [Finset.sum_const, nsmul_eq_mul, hne]
      rw [heq_op, heq_op] at h h1
      rw [h, h1, hmean_c]
  | m + 2, _, f, u, v => by
      have hstep : ∀ g : ℕ → ZMod q → ℝ,
          ((crossPrimeKirchhoffOpL p q hpq c s L (m + 2))^[m + 2] g) u v =
            crossPrimeKirchhoffOpL p q hpq c s L (m + 2)
              ((crossPrimeKirchhoffOpL p q hpq c s L (m + 1))^[m + 1]
                (fun u' v' => primeFibreAvg p (m + 2) (fun w => g w v') u')) u v := fun g => by
        rw [Function.iterate_succ_apply',
          crossPrimeL_eq_of_fibreAvg hp hp2 hpq (by omega : 2 ≤ m + 2)]
        have hfn : (fun u' v' => primeFibreAvg p (m + 2)
            (fun w => ((crossPrimeKirchhoffOpL p q hpq c s L (m + 2))^[m + 1] g) w v') u') =
            (crossPrimeKirchhoffOpL p q hpq c s L (m + 1))^[m + 1]
              (fun u' v' => primeFibreAvg p (m + 2) (fun w => g w v') u') := by
          funext u' v'
          exact crossPrimeL_iterate_fibreAvg hp hp2 hpq (by omega : 2 ≤ m + 2) (m + 1) g u' v'
        rw [hfn]
      rw [hstep f, hstep (crossPrimeModQProj p q (m + 2) f)]
      have hinner : ∀ u' v',
          ((crossPrimeKirchhoffOpL p q hpq c s L (m + 1))^[m + 1]
            (fun x y => primeFibreAvg p (m + 2) (fun w => f w y) x)) u' v' =
          ((crossPrimeKirchhoffOpL p q hpq c s L (m + 1))^[m + 1]
            (fun x y => primeFibreAvg p (m + 2)
              (fun w => crossPrimeModQProj p q (m + 2) f w y) x)) u' v' := fun u' v' => by
        rw [crossPrimeKirchhoffOpL_iterate_collapse hp hp2 hpq hc L (by omega : 1 ≤ m + 1)
            (fun x y => primeFibreAvg p (m + 2) (fun w => f w y) x),
          crossPrimeKirchhoffOpL_iterate_collapse hp hp2 hpq hc L (by omega : 1 ≤ m + 1)
            (fun x y => primeFibreAvg p (m + 2) (fun w => crossPrimeModQProj p q (m + 2) f w y) x)]
        have hfavg_eq :
            crossPrimeModQProj p q (m + 1)
              (fun x y => primeFibreAvg p (m + 2) (fun w => f w y) x) =
            crossPrimeModQProj p q (m + 1)
              (fun x y => primeFibreAvg p (m + 2)
                (fun w => crossPrimeModQProj p q (m + 2) f w y) x) := by
          funext _x y
          unfold crossPrimeModQProj
          rw [primeCoprimeMean_primeFibreAvg hp (by omega : 1 ≤ m + 1) (fun w => f w y),
            primeCoprimeMean_primeFibreAvg hp (by omega : 1 ≤ m + 1)]
          unfold primeCoprimeMean
          have hne : ((primeCoprimeClasses p (m + 2)).card : ℝ) ≠ 0 := by
            rw [primeCoprimeClasses_card hp (by omega : 1 ≤ m + 2)]
            exact_mod_cast (Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos _)).ne'
          simp [Finset.sum_const, nsmul_eq_mul, hne]
        rw [hfavg_eq]
      rw [show (crossPrimeKirchhoffOpL p q hpq c s L (m + 1))^[m + 1]
            (fun u' v' => primeFibreAvg p (m + 2) (fun w => f w v') u') =
          (crossPrimeKirchhoffOpL p q hpq c s L (m + 1))^[m + 1]
            (fun u' v' => primeFibreAvg p (m + 2)
              (fun w => crossPrimeModQProj p q (m + 2) f w v') u') from
          funext fun u' => funext fun v' => hinner u' v']

/-- Specialisation of `r`-step `Π_q` collapse to the canonical joint operator. -/
theorem crossPrimeKirchhoffOp_iterate_collapse {p q r : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hpq : Nat.Coprime p q) {c : ℤ} {s : ℝ} (hc : c % (p : ℤ) ≠ 0) (hr : 1 ≤ r)
    (f : ℕ → ZMod q → ℝ) (u : ℕ) (v : ZMod q) :
    ((crossPrimeKirchhoffOp p q hpq c s r)^[r] f) u v =
      ((crossPrimeKirchhoffOp p q hpq c s r)^[r] (crossPrimeModQProj p q r f)) u v :=
  crossPrimeKirchhoffOpL_iterate_collapse hp hp2 hpq hc (crossPrimeJointPeriod p q r) hr f u v

private lemma two_pow_totient_zmod_eq_one {q : ℕ} (hq : 1 ≤ q) (h2q : Nat.Coprime 2 q) :
    (2 : ZMod q) ^ Nat.totient q = 1 := by
  have : NeZero q := ⟨by omega⟩
  let u2 : (ZMod q)ˣ := ZMod.unitOfCoprime 2 h2q
  have hcard : Fintype.card (ZMod q)ˣ = Nat.totient q := ZMod.card_units_eq_totient q
  have hpow : u2 ^ Nat.totient q = 1 := by rw [← hcard]; exact pow_card_eq_one
  have hval := congrArg (fun u : (ZMod q)ˣ => (u : ZMod q)) hpow
  dsimp only [u2] at hval
  rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at hval
  exact hval

private lemma primeCoprimeMean_singleExp {p r a : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) (ha : 1 ≤ a) (g : ℕ → ℝ) :
    primeCoprimeMean p r (primeSingleExpOp p c r a g) =
      (1 / (p : ℝ)) * primeCoprimeMean p r g := by
  have h := primeWeightedStepOp_preserves_mean_scaled hp hp2 (c := c) (A := a) hr hc
    (fun b => if b = a then (1 : ℝ) else 0) g
  have heq : ∀ z : ℕ, primeWeightedStepOp p c a r (fun b => if b = a then (1 : ℝ) else 0) g z =
      primeSingleExpOp p c r a g z := fun z => by
    unfold primeWeightedStepOp
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb])
      (fun hmem => absurd (Finset.mem_Icc.mpr ⟨ha, le_rfl⟩) hmem)]
    simp
  have hm : primeWeightMean p a (fun b => if b = a then (1 : ℝ) else 0) = 1 / (p : ℝ) := by
    unfold primeWeightMean
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb])
      (fun hmem => absurd (Finset.mem_Icc.mpr ⟨ha, le_rfl⟩) hmem)]
    simp
  rw [show primeWeightedStepOp p c a r (fun b => if b = a then (1 : ℝ) else 0) g =
      primeSingleExpOp p c r a g from funext heq, hm] at h
  exact h

/-- **Exact Cross-Prime Intertwining (`Π_q ∘ K = Q ∘ Π_q`).** -/
theorem primeCoprimeMean_crossPrimeKirchhoffOp_eq {p q r : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hq : 1 ≤ q) (hpq : Nat.Coprime p q) (h2q : Nat.Coprime 2 q)
    {c : ℤ} {s : ℝ} (hs : 0 < s) (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0)
    (f : ℕ → ZMod q → ℝ) (v : ZMod q) :
    primeCoprimeMean p r (fun u => crossPrimeKirchhoffOp p q hpq c s r f u v) =
      reducedModQKirchhoffOp p q hpq c s (fun v' => primeCoprimeMean p r (fun u' => f u' v')) v := by
  set M : ℕ := (p - 1) * p ^ r
  set d : ℕ := Nat.totient q
  have hM : 1 ≤ M := Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos r)
  have hd : 1 ≤ d := Nat.totient_pos.mpr hq
  have h2d : (2 : ZMod q) ^ d = 1 := two_pow_totient_zmod_eq_one hq h2q
  have hτ_per : ∀ a₀ k : ℕ,
      modQBackwardStep p q hpq c (a₀ + k * d) v = modQBackwardStep p q hpq c a₀ v := fun a₀ k => by
    unfold modQBackwardStep
    rw [pow_add, mul_comm k d, pow_mul, h2d, one_pow, mul_one]
  unfold primeCoprimeMean crossPrimeKirchhoffOp crossPrimeKirchhoffOpL crossPrimeJointPeriod
  rw [Finset.sum_comm, Finset.sum_div]
  have hterm : ∀ a ∈ Finset.Icc 1 (M * d),
      (∑ u ∈ primeCoprimeClasses p r, primeStepWeight p s (M * d) a *
        primeSingleExpOp p c r a (fun u' => f u' (modQBackwardStep p q hpq c a v)) u) /
        ((primeCoprimeClasses p r).card : ℝ) =
      (1 / (p : ℝ)) * (primeStepWeight p s (M * d) a *
        primeCoprimeMean p r (fun u' => f u' (modQBackwardStep p q hpq c a v))) := fun a ha => by
    rw [← Finset.mul_sum, mul_div_assoc]
    change primeStepWeight p s (M * d) a *
      primeCoprimeMean p r (primeSingleExpOp p c r a (fun u' => f u' (modQBackwardStep p q hpq c a v))) = _
    rw [primeCoprimeMean_singleExp hp hp2 hr hc (Finset.mem_Icc.mp ha).1]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_Icc_mul_eq_double_sum hd]
  unfold reducedModQKirchhoffOp
  congr 1
  refine Finset.sum_congr rfl fun a₀ ha₀ => ?_
  simp_rw [hτ_per a₀]
  rw [← Finset.sum_mul, sum_primeStepWeight_periodic_fold hs hM hd ha₀]
  unfold primeStepWeight primeCoprimeMean; rfl

/-! ## 3. Double Stochasticity, Product Weight, Uniqueness, & Foil-3 Split -/

theorem reducedModQKirchhoffOp_const_at_one {p q : ℕ} (hp : 0 < p) (hq : 1 ≤ q)
    (hpq : Nat.Coprime p q) (c : ℤ) (α : ℝ) (v : ZMod q) :
    reducedModQKirchhoffOp p q hpq c 1 (fun _ => α) v = α := by
  set d : ℕ := Nat.totient q
  have hd : 1 ≤ d := Nat.totient_pos.mpr hq
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hden : (2 : ℝ) ^ d - 1 ≠ 0 := by
    have : (1 : ℝ) < (2 : ℝ) ^ d := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  unfold reducedModQKirchhoffOp
  rw [← Finset.sum_mul]
  have hsum : ∑ a ∈ Finset.Icc 1 d, primeStepWeight p 1 d a = (p : ℝ) := by
    have hterm : ∀ a ∈ Finset.Icc 1 d,
        primeStepWeight p 1 d a = ((p : ℝ) / ((2 : ℝ) ^ d - 1)) * (2 : ℝ) ^ (d - a) := fun a _ => by
      unfold primeStepWeight; simp only [one_mul, Real.rpow_one, Real.rpow_natCast]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hrev : ∑ a ∈ Finset.Icc 1 d, (2 : ℝ) ^ (d - a) = ∑ i ∈ Finset.range d, (2 : ℝ) ^ i :=
      Finset.sum_bij (fun a _ => d - a)
        (fun a ha => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ha; omega))
        (fun a₁ h₁ a₂ h₂ heq => by
          have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
        (fun i hi => ⟨d - i, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hi; omega),
          by have := Finset.mem_range.mp hi; omega⟩)
        (fun _ _ => rfl)
    have hgeom : ∑ i ∈ Finset.range d, (2 : ℝ) ^ i = (2 : ℝ) ^ d - 1 := by
      have := geom_sum_mul (2 : ℝ) d; linarith
    rw [hrev, hgeom]; field_simp [hden]
  rw [hsum]; field_simp [hp_ne]

theorem reducedModQKirchhoffOp_sum_eq_at_one {p q : ℕ} [NeZero q] (hp : 0 < p)
    (hpq : Nat.Coprime p q) (h2q : Nat.Coprime 2 q) (c : ℤ) (g : ZMod q → ℝ) :
    ∑ v : ZMod q, reducedModQKirchhoffOp p q hpq c 1 g v = ∑ v : ZMod q, g v := by
  unfold reducedModQKirchhoffOp
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hterm : ∀ a ∈ Finset.Icc 1 (Nat.totient q),
      ∑ v : ZMod q, primeStepWeight p 1 (Nat.totient q) a * g (modQBackwardStep p q hpq c a v) =
        primeStepWeight p 1 (Nat.totient q) a * ∑ v : ZMod q, g v := fun a _ => by
    rw [← Finset.mul_sum]
    congr 1
    exact (Equiv.ofBijective _ (modQBackwardStep_bijective p q hpq h2q c a)).sum_comp g
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← mul_assoc]
  have h1 := reducedModQKirchhoffOp_const_at_one hp (Nat.pos_of_ne_zero (NeZero.ne q)) hpq c 1 0
  unfold reducedModQKirchhoffOp at h1
  rw [← Finset.sum_mul, mul_one] at h1
  rw [h1, one_mul]

/-- When `f` is independent of `v`, `crossPrimeKirchhoffOp` reduces identically to `#625`. -/
theorem crossPrimeKirchhoffOp_indep_v_eq {p q r : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hq : 1 ≤ q) (hpq : Nat.Coprime p q) {c : ℤ} {s : ℝ} (hs : 0 < s) (hr : 1 ≤ r)
    (g : ℕ → ℝ) (u : ℕ) (v : ZMod q) :
    crossPrimeKirchhoffOp p q hpq c s r (fun u' _ => g u') u v = primeKirchhoffOp p c s r g u := by
  set P : ℕ := (p - 1) * p ^ r
  set d : ℕ := Nat.totient q
  have hP : 1 ≤ P := Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos r)
  have hd : 1 ≤ d := Nat.totient_pos.mpr hq
  have h2P : (2 : ℤ) ^ P % (p : ℤ) ^ (r + 1) = 1 := by
    have h := two_pow_totient_mod_prime_pow hp hp2 (by omega : 1 ≤ r + 1)
    exact_mod_cast (show 2 ^ P % p ^ (r + 1) = 1 by simpa [P] using h)
  have hsingle_per : ∀ a₀ k : ℕ, 1 ≤ a₀ →
      primeSingleExpOp p c r (a₀ + k * P) g u = primeSingleExpOp p c r a₀ g u := fun a₀ k ha₀ => by
    rw [primeSingleExpOp_eq_sum_lifts p c r (a₀ + k * P) (by omega),
      primeSingleExpOp_eq_sum_lifts p c r a₀ ha₀]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    have h2eq : (2 : ℤ) ^ (a₀ + k * P) ≡ (2 : ℤ) ^ a₀ [ZMOD (p : ℤ) ^ (r + 1)] := by
      have h2m : (2 : ℤ) ^ P ≡ 1 [ZMOD (p : ℤ) ^ (r + 1)] := by
        rw [Int.ModEq, h2P]
        have hlt1 : (1 : ℤ) < (p : ℤ) ^ (r + 1) := by
          have : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast (by have := hp.two_le; omega : 3 ≤ p)
          calc (1 : ℤ) < 3 := by norm_num
            _ ≤ (p : ℤ) ^ (r + 1) := by
                calc (3 : ℤ) = 3 ^ 1 := by norm_num
                  _ ≤ (p : ℤ) ^ 1 := pow_le_pow_left₀ (by norm_num) this 1
                  _ ≤ (p : ℤ) ^ (r + 1) := pow_le_pow_right₀ (by linarith) (by omega)
        exact (Int.emod_eq_of_lt (by norm_num) hlt1).symm
      rw [pow_add (2 : ℤ) a₀ (k * P), mul_comm k P, pow_mul (2 : ℤ) P k]
      simpa using (Int.ModEq.refl ((2 : ℤ) ^ a₀)).mul (h2m.pow k)
    set ym : ℤ := ((u % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r
    set n1 : ℤ := (2 : ℤ) ^ (a₀ + k * P) * ym - c
    set n2 : ℤ := (2 : ℤ) ^ a₀ * ym - c
    have hdiff_dvd : ((p : ℤ) ^ (r + 1)) ∣ (n1 - n2) := by
      have hsub : ((p : ℤ) ^ (r + 1)) ∣ ((2 : ℤ) ^ (a₀ + k * P) - (2 : ℤ) ^ a₀) := by
        have := Int.ModEq.dvd h2eq.symm
        simpa using this
      have heq : n1 - n2 = ((2 : ℤ) ^ (a₀ + k * P) - (2 : ℤ) ^ a₀) * ym := by dsimp [n1, n2]; ring
      rw [heq]; exact dvd_mul_of_dvd_left hsub ym
    rcases hdiff_dvd with ⟨t, ht⟩
    have hn1_eq : n1 = n2 + (t * (p : ℤ) ^ r) * (p : ℤ) := by
      rw [pow_succ] at ht; linarith
    have hmodp : n1 % (p : ℤ) = n2 % (p : ℤ) := by rw [hn1_eq, Int.add_mul_emod_self_right]
    have hdiv_eq : n1 / (p : ℤ) = n2 / (p : ℤ) + t * (p : ℤ) ^ r := by
      rw [hn1_eq, Int.add_mul_ediv_right _ _ (by exact_mod_cast hp.pos.ne')]
    have himp : intModPrimePow p r (n1 / (p : ℤ)) = intModPrimePow p r (n2 / (p : ℤ)) := by
      rw [hdiv_eq, intModPrimePow_add_mul]
    simp only [hmodp, himp]
  change crossPrimeKirchhoffOpL p q hpq c s (P * d) r (fun u' _ => g u') u v =
    primeKirchhoffOp p c s r g u
  unfold crossPrimeKirchhoffOpL
  rw [show P * d = d * P from Nat.mul_comm P d, sum_Icc_mul_eq_double_sum hP]
  rw [← primePeriodicStepOp_one_const_eq_primeKirchhoffOp]
  unfold primePeriodicStepOp primeWeightedStepOp primePeriodicWeightFn primePeriodicPeriod
  simp only [one_mul, mul_one]
  refine Finset.sum_congr rfl fun a₀ ha₀ => ?_
  have ha1 : 1 ≤ a₀ := (Finset.mem_Icc.mp ha₀).1
  have hrew : ∀ k ∈ Finset.range d,
      primeStepWeight p s (d * P) (a₀ + k * P) * primeSingleExpOp p c r (a₀ + k * P) g u =
        primeStepWeight p s (d * P) (a₀ + k * P) * primeSingleExpOp p c r a₀ g u :=
    fun k _ => by rw [hsingle_per a₀ k ha1]
  rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul, sum_primeStepWeight_periodic_fold hs hd hP ha₀]
  congr 1

/-- Product stationary weight `(u, _v) ↦ primeKirchhoffWeight p c 1 r u` is fixed by `K`. -/
theorem crossPrimeKirchhoffOp_fixes_product_weight {p q r : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hq : 1 ≤ q) (hpq : Nat.Coprime p q) {c : ℤ} (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0)
    (u : ℕ) (v : ZMod q) :
    crossPrimeKirchhoffOp p q hpq c 1 r (fun u' _ => primeKirchhoffWeight p c 1 r u') u v =
      primeKirchhoffWeight p c 1 r u := by
  rw [crossPrimeKirchhoffOp_indep_v_eq hp hp2 hq hpq one_pos hr]
  unfold primeKirchhoffWeight
  have hlam1 : primeKirchhoffEigenval p 1 = 1 := by unfold primeKirchhoffEigenval; norm_num
  simp_rw [hlam1, inv_one, one_pow, one_mul]
  rw [← Function.iterate_succ_apply' (primeKirchhoffOp p c 1 r) r (fun _ => 1)]
  have hsucc : ∀ f : ℕ → ℝ, ((primeKirchhoffOp p c 1 r)^[r + 1] f) u =
      ((primeKirchhoffOp p c 1 r)^[r] f) u := fun f => by
    rw [← show primePeriodicStepOp p c 1 1 r (fun _ => 1) = primeKirchhoffOp p c 1 r from
        funext fun g => funext fun y =>
          primePeriodicStepOp_one_const_eq_primeKirchhoffOp p c 1 r g y,
      primePeriodicStepOp_iterate_succ_eq_smul hp hp2 one_pos le_rfl hr hc (fun _ => rfl) f u]
    have hp1 : primePeriodicEigenval p 1 1 (fun _ => 1) = 1 := by
      unfold primePeriodicEigenval; norm_num
    rw [hp1, one_mul]
  exact hsucc (fun _ => 1)

/-- **Unique Constant Harmonic Space on `ZMod q` (`q ≥ 3`, `IsUnit (c : ZMod q)`).** -/
theorem reducedModQKirchhoffOp_fixed_const {p q : ℕ} [NeZero q] (hp : 0 < p) (hq3 : 3 ≤ q)
    (hpq : Nat.Coprime p q) (h2q : Nat.Coprime 2 q) {c : ℤ} (hc_unit : IsUnit (c : ZMod q))
    {g : ZMod q → ℝ} (hfix : ∀ v : ZMod q, reducedModQKirchhoffOp p q hpq c 1 g v = g v) :
    ∀ v : ZMod q, g v = g 0 := by
  set d : ℕ := Nat.totient q
  have hd2 : 2 ≤ d := by
    have hev : Even d := Nat.totient_even (by omega)
    have hpos : 0 < d := Nat.totient_pos.mpr (by omega)
    rcases hev with ⟨m, hm⟩; omega
  have hw_pos : ∀ a ∈ Finset.Icc 1 d, 0 < (1 / (p : ℝ)) * primeStepWeight p 1 d a := fun a _ =>
    mul_pos (by positivity) (primeStepWeight_pos hp one_pos (by omega))
  have hw_sum : ∑ a ∈ Finset.Icc 1 d, (1 / (p : ℝ)) * primeStepWeight p 1 d a = 1 := by
    have h1 := reducedModQKirchhoffOp_const_at_one hp (by omega) hpq c 1 0
    unfold reducedModQKirchhoffOp at h1
    simpa [Finset.mul_sum] using h1
  obtain ⟨vmax, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod q)) g
    ⟨0, Finset.mem_univ _⟩
  set M : ℝ := g vmax
  set S : Finset (ZMod q) := Finset.univ.filter (fun v => g v = M)
  have hvmax_in : vmax ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hS_bwd : ∀ a ∈ Finset.Icc 1 d, ∀ v ∈ S, modQBackwardStep p q hpq c a v ∈ S :=
    fun a ha v hv => by
      have hgv : g v = M := (Finset.mem_filter.mp hv).2
      have hsum_eq : ∑ b ∈ Finset.Icc 1 d,
          ((1 / (p : ℝ)) * primeStepWeight p 1 d b) * (M - g (modQBackwardStep p q hpq c b v)) = 0 := by
        have hfx := hfix v
        unfold reducedModQKirchhoffOp at hfx
        have hM_eq : M = ∑ b ∈ Finset.Icc 1 d, ((1 / (p : ℝ)) * primeStepWeight p 1 d b) * M := by
          rw [← Finset.sum_mul, hw_sum, one_mul]
        have hsub : M - g v = ∑ b ∈ Finset.Icc 1 d,
            ((1 / (p : ℝ)) * primeStepWeight p 1 d b) * (M - g (modQBackwardStep p q hpq c b v)) := by
          have hrhs : ∑ b ∈ Finset.Icc 1 d,
              ((1 / (p : ℝ)) * primeStepWeight p 1 d b) * (M - g (modQBackwardStep p q hpq c b v)) =
              (∑ b ∈ Finset.Icc 1 d, ((1 / (p : ℝ)) * primeStepWeight p 1 d b) * M) -
              (∑ b ∈ Finset.Icc 1 d, ((1 / (p : ℝ)) * primeStepWeight p 1 d b) * g (modQBackwardStep p q hpq c b v)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun b _ => by ring
          rw [hrhs, ← hM_eq, ← hfx, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun b _ => by ring
        linarith
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun b hb =>
        mul_nonneg (hw_pos b hb).le (sub_nonneg.mpr (hmax _ (Finset.mem_univ _))))).mp hsum_eq a ha
      have hge : M - g (modQBackwardStep p q hpq c a v) = 0 :=
        (mul_eq_zero.mp hzero).resolve_left (hw_pos a ha).ne'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
  have hS_fwd : ∀ a ∈ Finset.Icc 1 d, ∀ w ∈ S, modQForwardStep p q h2q c a w ∈ S :=
    fun a ha w hw => by
      have hsub : S.image (modQBackwardStep p q hpq c a) ⊆ S := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩; exact hS_bwd a ha v hv
      have hcard : (S.image (modQBackwardStep p q hpq c a)).card = S.card :=
        Finset.card_image_of_injective S (modQBackwardStep_bijective p q hpq h2q c a).1
      have heq_img : S.image (modQBackwardStep p q hpq c a) = S :=
        Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      rcases Finset.mem_image.mp (heq_img ▸ hw) with ⟨v, hv, htv⟩
      have : modQForwardStep p q h2q c a w = v := by
        rw [← htv, modQForwardStep_backward_cancel]
      rwa [this]
  set δ : ZMod q := modQPInv p q hpq * (c : ZMod q)
  have hS_shift : ∀ v ∈ S, v - δ ∈ S := fun v hv => by
    rw [← modQ_four_step_commutator p q hpq h2q c v]
    exact hS_fwd 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) _
      (hS_bwd 2 (Finset.mem_Icc.mpr ⟨by omega, hd2⟩) _
        (hS_bwd 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) _
          (hS_fwd 2 (Finset.mem_Icc.mpr ⟨by omega, hd2⟩) v hv)))
  have hS_iter : ∀ n : ℕ, vmax - (n : ZMod q) * δ ∈ S := fun n => by
    induction n with
    | zero => simpa using hvmax_in
    | succ n ih =>
        have h := hS_shift _ ih
        simpa [Nat.cast_add, add_mul, sub_sub] using h
  have hδ_unit : IsUnit δ :=
    (Units.isUnit (ZMod.unitOfCoprime p hpq)⁻¹).mul hc_unit
  rcases hδ_unit with ⟨uδ, huδ⟩
  have hS_all : ∀ v : ZMod q, g v = M := fun v => by
    let n : ℕ := ((vmax - v) * ((uδ⁻¹ : (ZMod q)ˣ) : ZMod q)).val
    have hn_eq : vmax - (n : ZMod q) * δ = v := by
      have hcast : (n : ZMod q) = (vmax - v) * ((uδ⁻¹ : (ZMod q)ˣ) : ZMod q) :=
        ZMod.natCast_zmod_val _
      rw [hcast, ← huδ, mul_assoc]
      have hmul : ((uδ⁻¹ : (ZMod q)ˣ) : ZMod q) * (uδ : ZMod q) = 1 := by
        simp [← Units.val_mul]
      rw [hmul, mul_one]; ring
    have hv_in : v ∈ S := hn_eq ▸ hS_iter n
    exact (Finset.mem_filter.mp hv_in).2
  intro v; rw [hS_all v, hS_all 0]

/-- **Unique Uniform Mod-`q` Joint Fixed Space (`q ≥ 3`, `IsUnit (c : ZMod q)`).** -/
theorem crossPrimeKirchhoffOp_fixed_unique_uniform {p q r : ℕ} [NeZero q] (hp : Nat.Prime p)
    (hp2 : p ≠ 2) (hq3 : 3 ≤ q) (hpq : Nat.Coprime p q) (h2q : Nat.Coprime 2 q)
    {c : ℤ} (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) (hc_unit : IsUnit (c : ZMod q))
    {f : ℕ → ZMod q → ℝ}
    (hfix : ∀ u v, crossPrimeKirchhoffOp p q hpq c 1 r f u v = f u v) :
    ∀ u v, f u v = primeCoprimeMean p r (fun u' => f u' 0) * primeKirchhoffWeight p c 1 r u := by
  have hq_fix : ∀ v : ZMod q,
      reducedModQKirchhoffOp p q hpq c 1 (fun v' => primeCoprimeMean p r (fun u' => f u' v')) v =
        primeCoprimeMean p r (fun u' => f u' v) := fun v => by
    rw [← primeCoprimeMean_crossPrimeKirchhoffOp_eq hp hp2 (by omega) hpq h2q one_pos hr hc f v]
    congr 1; funext u; exact hfix u v
  have hconst := reducedModQKirchhoffOp_fixed_const hp.pos hq3 hpq h2q hc_unit hq_fix
  have hiter : ∀ k u v, ((crossPrimeKirchhoffOp p q hpq c 1 r)^[k] f) u v = f u v := fun k => by
    induction k with
    | zero => intro u v; rfl
    | succ k ih =>
        intro u v; rw [Function.iterate_succ_apply]
        have : crossPrimeKirchhoffOp p q hpq c 1 r f = f := funext fun x => funext fun y => hfix x y
        rw [this, ih u v]
  intro u v
  have hc_proj : crossPrimeModQProj p q r f =
      fun _ _ => primeCoprimeMean p r (fun u' => f u' 0) :=
    funext fun _ => funext fun v' => hconst v'
  rw [← hiter r u v, crossPrimeKirchhoffOp_iterate_collapse hp hp2 hpq hc hr f u v, hc_proj]
  have hindep : ∀ k x y,
      ((crossPrimeKirchhoffOp p q hpq c 1 r)^[k] (fun _ _ => primeCoprimeMean p r (fun u' => f u' 0))) x y =
      ((primeKirchhoffOp p c 1 r)^[k] (fun _ => primeCoprimeMean p r (fun u' => f u' 0))) x := fun k => by
    induction k with
    | zero => intro x y; rfl
    | succ k ih =>
        intro x y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hfn : (crossPrimeKirchhoffOp p q hpq c 1 r)^[k]
            (fun _ _ => primeCoprimeMean p r (fun u' => f u' 0)) =
            fun a _ => ((primeKirchhoffOp p c 1 r)^[k]
              (fun _ => primeCoprimeMean p r (fun u' => f u' 0))) a :=
          funext fun a => funext fun b => ih a b
        rw [hfn, crossPrimeKirchhoffOp_indep_v_eq hp hp2 (by omega) hpq one_pos hr]
  rw [hindep r u v]
  have hsmul : ∀ k : ℕ, ∀ α : ℝ, ∀ x : ℕ,
      ((primeKirchhoffOp p c 1 r)^[k] (fun _ => α)) x =
        α * ((primeKirchhoffOp p c 1 r)^[k] (fun _ => 1)) x := fun k α => by
    induction k with
    | zero => intro x; simp
    | succ k ih =>
        intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          show (primeKirchhoffOp p c 1 r)^[k] (fun _ => α) =
            fun z => α * ((primeKirchhoffOp p c 1 r)^[k] (fun _ => 1)) z from funext ih,
          primeKirchhoffOp_smul]
  rw [hsmul r]
  unfold primeKirchhoffWeight
  have hlam1 : primeKirchhoffEigenval p 1 = 1 := by unfold primeKirchhoffEigenval; norm_num
  rw [hlam1, inv_one, one_pow, one_mul]

/-- **Foil-3 Invariant-Component Split (`(c : ZMod q) = 0`, `q ≥ 3`):**
Both `1_{v = 0} · h_{p, r}^{(c, 1)}` and `1_{v ≠ 0} · h_{p, r}^{(c, 1)}` are fixed by `K`. -/
theorem crossPrimeKirchhoffOp_foil3_zero_split {p q r : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hq : 1 ≤ q) (hpq : Nat.Coprime p q) (h2q : Nat.Coprime 2 q)
    {c : ℤ} (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) (hc0 : (c : ZMod q) = 0)
    (u : ℕ) (v : ZMod q) :
    crossPrimeKirchhoffOp p q hpq c 1 r
      (fun u' v' => (if v' = 0 then (1 : ℝ) else 0) * primeKirchhoffWeight p c 1 r u') u v =
      (if v = 0 then (1 : ℝ) else 0) * primeKirchhoffWeight p c 1 r u ∧
    crossPrimeKirchhoffOp p q hpq c 1 r
      (fun u' v' => (if v' ≠ 0 then (1 : ℝ) else 0) * primeKirchhoffWeight p c 1 r u') u v =
      (if v ≠ 0 then (1 : ℝ) else 0) * primeKirchhoffWeight p c 1 r u := by
  have hiff : ∀ a : ℕ, modQBackwardStep p q hpq c a v = 0 ↔ v = 0 := fun a => by
    constructor
    · intro h
      have h0 : modQBackwardStep p q hpq c a 0 = 0 := by
        unfold modQBackwardStep; rw [hc0]; simp
      exact (modQBackwardStep_bijective p q hpq h2q c a).1 (by rwa [h0])
    · intro hv; subst hv; unfold modQBackwardStep; rw [hc0]; simp
  have hgen : ∀ P : Prop, [Decidable P] →
      (∀ a : ℕ, (modQBackwardStep p q hpq c a v = 0) ↔ (v = 0)) →
      crossPrimeKirchhoffOp p q hpq c 1 r
        (fun u' v' => (if (if P then v' = 0 else v' ≠ 0) then (1 : ℝ) else 0) *
          primeKirchhoffWeight p c 1 r u') u v =
      (if (if P then v = 0 else v ≠ 0) then (1 : ℝ) else 0) *
        primeKirchhoffWeight p c 1 r u := fun P _ _ => by
    unfold crossPrimeKirchhoffOp crossPrimeKirchhoffOpL
    have hpull : ∀ a ∈ Finset.Icc 1 (crossPrimeJointPeriod p q r),
        primeSingleExpOp p c r a
          (fun u' => (if (if P then modQBackwardStep p q hpq c a v = 0
              else modQBackwardStep p q hpq c a v ≠ 0) then (1 : ℝ) else 0) *
            primeKirchhoffWeight p c 1 r u') u =
        (if (if P then v = 0 else v ≠ 0) then (1 : ℝ) else 0) *
          primeSingleExpOp p c r a (fun u' => primeKirchhoffWeight p c 1 r u') u := fun a _ => by
        have : (if (if P then modQBackwardStep p q hpq c a v = 0
              else modQBackwardStep p q hpq c a v ≠ 0) then (1 : ℝ) else 0) =
            (if (if P then v = 0 else v ≠ 0) then (1 : ℝ) else 0) := by
          by_cases hP : P <;> simp [hP, hiff a]
        rw [this]
        exact primeSingleExpOp_smul p c r a _ _ u
    rw [Finset.sum_congr rfl fun a ha => by rw [hpull a ha],
      show (∑ a ∈ Finset.Icc 1 (crossPrimeJointPeriod p q r),
        primeStepWeight p 1 (crossPrimeJointPeriod p q r) a *
          ((if (if P then v = 0 else v ≠ 0) then (1 : ℝ) else 0) *
            primeSingleExpOp p c r a (fun u' => primeKirchhoffWeight p c 1 r u') u)) =
        (if (if P then v = 0 else v ≠ 0) then (1 : ℝ) else 0) *
          crossPrimeKirchhoffOp p q hpq c 1 r (fun u' _ => primeKirchhoffWeight p c 1 r u') u v
        from by unfold crossPrimeKirchhoffOp crossPrimeKirchhoffOpL; rw [Finset.mul_sum]; congr 1; ext a; ring]
    rw [crossPrimeKirchhoffOp_fixes_product_weight hp hp2 hq hpq hr hc u v]
  exact ⟨by simpa using hgen True hiff, by simpa using hgen False hiff⟩

end CollatzAnalytic.CrossPrimeCompositeKirchhoffBase

-- APAF Bioinformatics | CrossPrimeCompositeKirchhoffBase.lean | Approved | 2026-12-24
