/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic
import CollatzAnalytic.KrasikovAdditiveBlockConvolutionAndMultiFactorQ1Base
import CollatzAnalytic.KrasikovUnitGroupAdditiveEnergyAndBallCoincidenceBase

/-!
# Self-Convolution Projection, Parseval Energy & Extremal Monotonicity (`SB #702` Base)

Unconditional, non-closing Side-A foundations (`collatz_conjecture_closed = false`; zero
`sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy
`#613`/`#614`/`#689` hub imports; reuses `SB #678` `addConv`/`probAddFT`/`parseval_probAddFT`
and `SB #694` `unitGroupFinset`/`modProj`/`addRepCount_unitGroupFinset`):

1. **Finite-group convolution & pushforward** (`grpConv`, `grpPush`, `addConvR`, `addPushR`,
   `mulConvU`, `mulPushU`, `unitModProj`).
2. **Exact projection commutation** along any group homomorphism (`grpPush_grpConv_comm`),
   specialised to additive `modProj : ZMod (p^M) →+* ZMod (p^k)` and multiplicative
   `unitModProj : (ZMod (p^M))ˣ →* (ZMod (p^k))ˣ`.
3. **Exact collision/autocorrelation energy & Parseval identities** for both additive `ZMod N`
   (reusing `SB #678` `parseval_probAddFT` and `probAddFT_addConv`) and multiplicative
   `(ZMod (p^M))ˣ` (transporting along `IsCyclic (ZMod (p^M))ˣ`).
4. **Exact extremal monotonicity** (`min μ ≤ min (μ * ν)` and `max (μ * ν) ≤ max μ`) on any
   finite group, showing why self-convolution flattening moves only in the non-closing direction.
5. **Exact additive lower bound on units** (`(p - 2) p^(M-1) m^2 ≤ (μ *_{add} μ)(u)`) for all
   odd primes `p ≥ 3` and `M ≥ 1`, reusing `SB #694` `addRepCount_unitGroupFinset`.
-/

namespace CollatzAnalytic.KrasikovSelfConvProjectionAndCharFactorisationBase

noncomputable section

open scoped BigOperators
open CollatzAnalytic.KrasikovAdditiveBlockConvolutionAndMultiFactorQ1Base
open CollatzAnalytic.KrasikovConductorFourierCocycleBase
open CollatzAnalytic.KrasikovUnitGroupAdditiveEnergyAndBallCoincidenceCore

/-! ## 1. Generic Finite-Group Convolution & Pushforward -/

/-- Generic convolution `(μ * ν)(z) = ∑_{x ∈ G} μ(x) ν(x⁻¹ z)` on a finite group `G`. -/
def grpConv {G R : Type*} [Fintype G] [Group G] [CommSemiring R]
    (μ ν : G → R) (z : G) : R :=
  ∑ x : G, μ x * ν (x⁻¹ * z)

/-- Generic pushforward `(π_* μ)(h) = ∑_{g : π g = h} μ(g)` along `π : G →* H`. -/
def grpPush {G H R : Type*} [Fintype G] [DecidableEq H] [Group G] [Group H] [CommSemiring R]
    (π : G →* H) (μ : G → R) (h : H) : R :=
  ∑ g : G, if π g = h then μ g else 0

/-- Real-valued additive convolution `(μ *_{add} ν)(z) = ∑_x μ(x) ν(z - x)` on `ZMod N`. -/
def addConvR (N : ℕ) [NeZero N] (μ ν : ZMod N → ℝ) (z : ZMod N) : ℝ :=
  ∑ x : ZMod N, μ x * ν (z - x)

/-- Real-valued additive pushforward along `π : ZMod N₁ →+ ZMod N₂`. -/
def addPushR {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (π : ZMod N₁ →+ ZMod N₂)
    (μ : ZMod N₁ → ℝ) (h : ZMod N₂) : ℝ :=
  ∑ g : ZMod N₁, if π g = h then μ g else 0

/-- Real-valued multiplicative convolution on `(ZMod N)ˣ`. -/
def mulConvU (N : ℕ) [NeZero N] (μ ν : (ZMod N)ˣ → ℝ) (z : (ZMod N)ˣ) : ℝ :=
  grpConv μ ν z

/-- Real-valued multiplicative pushforward along a group homomorphism on unit groups. -/
def mulPushU {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (π : (ZMod N₁)ˣ →* (ZMod N₂)ˣ)
    (μ : (ZMod N₁)ˣ → ℝ) (h : (ZMod N₂)ˣ) : ℝ :=
  grpPush π μ h

/-- Restriction of `modProj p M k` to the multiplicative unit groups. -/
def unitModProj (p M k : ℕ) (hk : k ≤ M) : (ZMod (p ^ M))ˣ →* (ZMod (p ^ k))ˣ :=
  Units.map (modProj p M k hk).toMonoidHom

/-- Exact bridge between real `addConvR` and complex `SB #678` `addConv`. -/
lemma addConvR_cast_eq_addConv {N : ℕ} [NeZero N] (μ ν : ZMod N → ℝ) (z : ZMod N) :
    ((addConvR N μ ν z : ℝ) : ℂ) =
      addConv N (fun x => (μ x : ℂ)) (fun y => (ν y : ℂ)) z := by
  unfold addConvR addConv
  push_cast
  rfl

/-- Total mass conservation for `grpConv`. -/
lemma grpConv_sum_eq {G R : Type*} [Fintype G] [Group G] [CommSemiring R]
    (μ ν : G → R) :
    ∑ z : G, grpConv μ ν z = (∑ x : G, μ x) * (∑ y : G, ν y) := by
  unfold grpConv
  rw [Finset.sum_comm]
  have hr : ∀ x : G, ∑ z : G, μ x * ν (x⁻¹ * z) = μ x * ∑ y : G, ν y := fun x => by
    rw [← Finset.mul_sum]
    exact congrArg (μ x * ·) (Equiv.sum_comp (Equiv.mulLeft x⁻¹) ν)
  simp_rw [hr, ← Finset.sum_mul]

/-- Total mass conservation for `grpPush`. -/
lemma grpPush_sum_eq {G H R : Type*} [Fintype G] [Fintype H] [DecidableEq H]
    [Group G] [Group H] [CommSemiring R] (π : G →* H) (μ : G → R) :
    ∑ h : H, grpPush π μ h = ∑ g : G, μ g := by
  unfold grpPush
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp

/-- Non-negativity of `grpConv`. -/
lemma grpConv_nonneg {G : Type*} [Fintype G] [Group G] {μ ν : G → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ x, 0 ≤ ν x) (z : G) :
    0 ≤ grpConv μ ν z :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (hν _)

/-- Non-negativity of `grpPush`. -/
lemma grpPush_nonneg {G H : Type*} [Fintype G] [DecidableEq H] [Group G] [Group H]
    {π : G →* H} {μ : G → ℝ} (hμ : ∀ x, 0 ≤ μ x) (h : H) :
    0 ≤ grpPush π μ h :=
  Finset.sum_nonneg fun g _ => by split_ifs <;> [exact hμ g; exact le_rfl]

/-- Total mass conservation for `addConvR`. -/
lemma addConvR_sum_eq {N : ℕ} [NeZero N] (μ ν : ZMod N → ℝ) :
    ∑ z : ZMod N, addConvR N μ ν z = (∑ x : ZMod N, μ x) * (∑ y : ZMod N, ν y) := by
  have h := addConv_sum_eq (N := N) (fun x => (μ x : ℂ)) (fun y => (ν y : ℂ))
  simp_rw [← addConvR_cast_eq_addConv] at h
  exact_mod_cast h

/-- Total mass conservation for `addPushR`. -/
lemma addPushR_sum_eq {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (π : ZMod N₁ →+ ZMod N₂) (μ : ZMod N₁ → ℝ) :
    ∑ h : ZMod N₂, addPushR π μ h = ∑ g : ZMod N₁, μ g := by
  unfold addPushR
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp

/-! ## 2. Exact Projection Commutation -/

/-- **Exact Projection Commutation on Any Finite Group:**
`π_* (μ * ν) = (π_* μ) * (π_* ν)` for every group homomorphism `π : G →* H`. -/
theorem grpPush_grpConv_comm {G H R : Type*} [Fintype G] [Fintype H] [DecidableEq H]
    [Group G] [Group H] [CommSemiring R] (π : G →* H) (μ ν : G → R) (h : H) :
    grpPush π (grpConv μ ν) h = grpConv (grpPush π μ) (grpPush π ν) h := by
  unfold grpPush grpConv
  have hlhs : ∑ g : G, (if π g = h then ∑ x : G, μ x * ν (x⁻¹ * g) else 0) =
      ∑ x : G, ∑ y : G, if π x * π y = h then μ x * ν y else 0 := by
    have h1 : ∀ g : G, (if π g = h then ∑ x : G, μ x * ν (x⁻¹ * g) else 0) =
        ∑ x : G, if π g = h then μ x * ν (x⁻¹ * g) else 0 := fun g => by
      split_ifs <;> simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    calc ∑ g : G, (if π g = h then μ x * ν (x⁻¹ * g) else 0)
        = ∑ y : G, (if π (x * y) = h then μ x * ν (x⁻¹ * (x * y)) else 0) :=
          (Equiv.sum_comp (Equiv.mulLeft x)
            (fun g => if π g = h then μ x * ν (x⁻¹ * g) else 0)).symm
      _ = ∑ y : G, if π x * π y = h then μ x * ν y else 0 :=
          Finset.sum_congr rfl fun y _ => by rw [map_mul, inv_mul_cancel_left]
  have hrhs : ∑ a : H, (∑ x : G, if π x = a then μ x else 0) *
        (∑ y : G, if π y = a⁻¹ * h then ν y else 0) =
      ∑ x : G, ∑ y : G, if π x * π y = h then μ x * ν y else 0 := by
    have hmul : ∀ a : H, (∑ x : G, if π x = a then μ x else 0) *
          (∑ y : G, if π y = a⁻¹ * h then ν y else 0) =
        ∑ x : G, ∑ y : G, if π x = a ∧ π y = a⁻¹ * h then μ x * ν y else 0 := fun a => by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hx : π x = a <;> by_cases hy : π y = a⁻¹ * h <;> simp [hx, hy]
    simp_rw [hmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (π x)]
    · by_cases hxy : π x * π y = h
      · have hy : π y = (π x)⁻¹ * h := eq_inv_mul_of_mul_eq hxy
        simp [hy]
      · have hy : π y ≠ (π x)⁻¹ * h := fun h' => hxy (by rw [h', mul_inv_cancel_left])
        simp [hy, hxy]
    · intro a _ ha
      simp [Ne.symm ha]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  exact hlhs.trans hrhs.symm

/-- Exact additive projection commutation along any `π : ZMod N₁ →+ ZMod N₂`. -/
theorem addPushR_addConvR_comm {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (π : ZMod N₁ →+ ZMod N₂) (μ ν : ZMod N₁ → ℝ) (h : ZMod N₂) :
    addPushR π (addConvR N₁ μ ν) h = addConvR N₂ (addPushR π μ) (addPushR π ν) h := by
  let πm : Multiplicative (ZMod N₁) →* Multiplicative (ZMod N₂) := AddMonoidHom.toMultiplicative π
  let μm : Multiplicative (ZMod N₁) → ℝ := fun g => μ g.toAdd
  let νm : Multiplicative (ZMod N₁) → ℝ := fun g => ν g.toAdd
  have hc := grpPush_grpConv_comm πm μm νm (Multiplicative.ofAdd h)
  have hconv : ∀ (N : ℕ) [NeZero N] (f g : ZMod N → ℝ) (z : ZMod N),
      grpConv (G := Multiplicative (ZMod N)) (fun a => f a.toAdd) (fun a => g a.toAdd)
        (Multiplicative.ofAdd z) = addConvR N f g z := fun N _ f g z => by
    unfold grpConv addConvR
    refine Fintype.sum_equiv Multiplicative.toAdd _ _ fun x => ?_
    simp [sub_eq_add_neg, add_comm]
  have hpush : ∀ (f : ZMod N₁ → ℝ) (y : ZMod N₂),
      grpPush πm (fun a => f a.toAdd) (Multiplicative.ofAdd y) = addPushR π f y := fun f y => by
    unfold grpPush addPushR
    refine Fintype.sum_equiv Multiplicative.toAdd _ _ fun x => ?_
    simp [πm]
  have hL : grpPush πm (grpConv μm νm) (Multiplicative.ofAdd h) =
      addPushR π (addConvR N₁ μ ν) h := by
    unfold grpPush addPushR
    refine Fintype.sum_equiv Multiplicative.toAdd _ _ fun x => ?_
    rw [show grpConv μm νm x = addConvR N₁ μ ν x.toAdd from hconv N₁ μ ν x.toAdd]
    simp [πm]
  have hR : grpConv (grpPush πm μm) (grpPush πm νm) (Multiplicative.ofAdd h) =
      addConvR N₂ (addPushR π μ) (addPushR π ν) h := by
    rw [show grpPush πm μm = fun a => addPushR π μ a.toAdd by
          funext a; exact hpush μ a.toAdd,
        show grpPush πm νm = fun a => addPushR π ν a.toAdd by
          funext a; exact hpush ν a.toAdd]
    exact hconv N₂ (addPushR π μ) (addPushR π ν) h
  exact hL.symm.trans (hc.trans hR)

/-- Exact additive projection commutation along `modProj p M k : ZMod (p^M) →+* ZMod (p^k)`. -/
theorem modProj_addConvR_comm {p M k : ℕ} [NeZero (p ^ M)] [NeZero (p ^ k)] (hk : k ≤ M)
    (μ ν : ZMod (p ^ M) → ℝ) (h : ZMod (p ^ k)) :
    addPushR (modProj p M k hk).toAddMonoidHom (addConvR (p ^ M) μ ν) h =
      addConvR (p ^ k) (addPushR (modProj p M k hk).toAddMonoidHom μ)
        (addPushR (modProj p M k hk).toAddMonoidHom ν) h :=
  addPushR_addConvR_comm _ μ ν h

/-- Exact multiplicative projection commutation along `unitModProj p M k`. -/
theorem unitModProj_mulConvU_comm {p M k : ℕ} [NeZero (p ^ M)] [NeZero (p ^ k)] (hk : k ≤ M)
    (μ ν : (ZMod (p ^ M))ˣ → ℝ) (h : (ZMod (p ^ k))ˣ) :
    mulPushU (unitModProj p M k hk) (mulConvU (p ^ M) μ ν) h =
      mulConvU (p ^ k) (mulPushU (unitModProj p M k hk) μ)
        (mulPushU (unitModProj p M k hk) ν) h :=
  grpPush_grpConv_comm (unitModProj p M k hk) μ ν h

/-! ## 3. Exact Collision Energy & Parseval Identities -/

/-- Exact finite-abelian self-convolution energy / autocorrelation identity:
`∑_z (μ * μ)(z)^2 = ∑_d (μ * μ̃)(d)^2` where `μ̃(y) = μ(y⁻¹)`. -/
theorem grpConv_self_energy_eq_autocorr {G : Type*} [Fintype G] [CommGroup G]
    (μ : G → ℝ) :
    ∑ z : G, (grpConv μ μ z) ^ 2 =
      ∑ d : G, (grpConv μ (fun y => μ y⁻¹) d) ^ 2 := by
  have expand : ∀ (ν : G → ℝ) (w : G),
      (grpConv μ ν w) ^ 2 = ∑ a : G, ∑ b : G, μ a * ν (a⁻¹ * w) * (μ b * ν (b⁻¹ * w)) := by
    intro ν w
    rw [sq]
    unfold grpConv
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  simp_rw [expand]
  have hlhs : ∑ z : G, ∑ a : G, ∑ b : G, μ a * μ (a⁻¹ * z) * (μ b * μ (b⁻¹ * z)) =
      ∑ a : G, ∑ b : G, ∑ c : G, μ a * μ c * (μ b * μ (b⁻¹ * a * c)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    calc ∑ z : G, μ a * μ (a⁻¹ * z) * (μ b * μ (b⁻¹ * z))
        = ∑ c : G, μ a * μ (a⁻¹ * (a * c)) * (μ b * μ (b⁻¹ * (a * c))) :=
          (Equiv.sum_comp (Equiv.mulLeft a)
            (fun z => μ a * μ (a⁻¹ * z) * (μ b * μ (b⁻¹ * z)))).symm
      _ = ∑ c : G, μ a * μ c * (μ b * μ (b⁻¹ * a * c)) :=
          Finset.sum_congr rfl fun c _ => by
            rw [inv_mul_cancel_left, ← mul_assoc b⁻¹ a c]
  have hrhs : ∑ d : G, ∑ a : G, ∑ b : G,
        μ a * μ (a⁻¹ * d)⁻¹ * (μ b * μ (b⁻¹ * d)⁻¹) =
      ∑ a : G, ∑ b : G, ∑ c : G, μ a * μ c * (μ b * μ (b⁻¹ * a * c)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    let e : G ≃ G := (Equiv.inv G).trans (Equiv.mulLeft b)
    calc ∑ d : G, μ a * μ (a⁻¹ * d)⁻¹ * (μ b * μ (b⁻¹ * d)⁻¹)
        = ∑ c : G, μ a * μ (a⁻¹ * (b * c⁻¹))⁻¹ * (μ b * μ (b⁻¹ * (b * c⁻¹))⁻¹) :=
          (Equiv.sum_comp e (fun d => μ a * μ (a⁻¹ * d)⁻¹ * (μ b * μ (b⁻¹ * d)⁻¹))).symm
      _ = ∑ c : G, μ a * μ c * (μ b * μ (b⁻¹ * a * c)) :=
          Finset.sum_congr rfl fun c _ => by
            have h1 : (b⁻¹ * (b * c⁻¹))⁻¹ = c := by rw [inv_mul_cancel_left, inv_inv]
            have h2 : (a⁻¹ * (b * c⁻¹))⁻¹ = b⁻¹ * a * c := by
              rw [mul_inv_rev, mul_inv_rev, inv_inv, inv_inv]
              ac_rfl
            rw [h1, h2]
            ring
  exact hlhs.trans hrhs.symm

/-- Exact additive self-convolution energy / autocorrelation identity on `ZMod N`. -/
theorem addConvR_self_energy_eq_autocorr {N : ℕ} [NeZero N] (μ : ZMod N → ℝ) :
    ∑ z : ZMod N, (addConvR N μ μ z) ^ 2 =
      ∑ d : ZMod N, (addConvR N μ (fun y => μ (-y)) d) ^ 2 := by
  let μm : Multiplicative (ZMod N) → ℝ := fun g => μ g.toAdd
  have hconv : ∀ (f g : ZMod N → ℝ) (z : ZMod N),
      grpConv (G := Multiplicative (ZMod N)) (fun a => f a.toAdd) (fun a => g a.toAdd)
        (Multiplicative.ofAdd z) = addConvR N f g z := fun f g z => by
    unfold grpConv addConvR
    refine Fintype.sum_equiv Multiplicative.toAdd _ _ fun x => ?_
    simp [sub_eq_add_neg, add_comm]
  have hc := grpConv_self_energy_eq_autocorr (G := Multiplicative (ZMod N)) μm
  have hL : ∑ z : ZMod N, (addConvR N μ μ z) ^ 2 =
      ∑ z : Multiplicative (ZMod N), (grpConv μm μm z) ^ 2 :=
    Fintype.sum_equiv Multiplicative.ofAdd _ _ fun z => by
      rw [hconv μ μ z]
  have hR : ∑ d : ZMod N, (addConvR N μ (fun y => μ (-y)) d) ^ 2 =
      ∑ d : Multiplicative (ZMod N), (grpConv μm (fun y => μm y⁻¹) d) ^ 2 :=
    Fintype.sum_equiv Multiplicative.ofAdd _ _ fun d => by
      rw [show (fun y : Multiplicative (ZMod N) => μm y⁻¹) = fun a => (fun y => μ (-y)) a.toAdd from rfl,
          hconv μ (fun y => μ (-y)) d]
  exact hL.trans (hc.trans hR.symm)

/-- Exact additive Parseval energy identity on `ZMod N` (reusing `SB #678`). -/
theorem addConvR_energy_eq_parseval {N : ℕ} [NeZero N] (μ ν : ZMod N → ℝ) :
    ∑ z : ZMod N, (addConvR N μ ν z) ^ 2 =
      (N : ℝ)⁻¹ * ∑ ξ : ZMod N,
        ‖probAddFT N (fun x => (μ x : ℂ)) ξ‖ ^ 2 *
          ‖probAddFT N (fun y => (ν y : ℂ)) ξ‖ ^ 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hp := parseval_probAddFT (N := N)
    (addConv N (fun x => (μ x : ℂ)) (fun y => (ν y : ℂ)))
  have hnorm_lhs : ∀ ξ : ZMod N,
      ‖probAddFT N (addConv N (fun x => (μ x : ℂ)) (fun y => (ν y : ℂ))) ξ‖ ^ 2 =
        ‖probAddFT N (fun x => (μ x : ℂ)) ξ‖ ^ 2 *
          ‖probAddFT N (fun y => (ν y : ℂ)) ξ‖ ^ 2 := fun ξ => by
    rw [probAddFT_addConv, norm_mul, mul_pow]
  have hnorm_rhs : ∀ z : ZMod N,
      ‖addConv N (fun x => (μ x : ℂ)) (fun y => (ν y : ℂ)) z‖ ^ 2 =
        (addConvR N μ ν z) ^ 2 := fun z => by
    rw [← addConvR_cast_eq_addConv, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm_lhs, hnorm_rhs] at hp
  field_simp [hN_ne]
  linarith

/-- Exact multiplicative self-convolution energy / autocorrelation identity on `(ZMod N)ˣ`. -/
theorem mulConvU_self_energy_eq_autocorr {N : ℕ} [NeZero N] (μ : (ZMod N)ˣ → ℝ) :
    ∑ z : (ZMod N)ˣ, (mulConvU N μ μ z) ^ 2 =
      ∑ d : (ZMod N)ˣ, (mulConvU N μ (fun y => μ y⁻¹) d) ^ 2 :=
  grpConv_self_energy_eq_autocorr μ

/-- Multiplicative Fourier character induced by `e : G ≃* Multiplicative (ZMod K)`. -/
def cyclicMulChar {G : Type*} {K : ℕ} [Group G] [NeZero K]
    (e : G ≃* Multiplicative (ZMod K)) (ξ : ZMod K) : G →* ℂ where
  toFun g := addCharNeg K (ξ * (e g).toAdd)
  map_one' := by simp
  map_mul' a b := by
    rw [map_mul, toAdd_mul, mul_add, addCharNeg_add]

/-- Exact multiplicative Parseval identity on any finite group isomorphic to `Multiplicative (ZMod K)`. -/
theorem grpConv_energy_eq_parseval_of_equiv_zmod {G : Type*} {K : ℕ}
    [Fintype G] [CommGroup G] [NeZero K]
    (e : G ≃* Multiplicative (ZMod K)) (μ ν : G → ℝ) :
    ∑ z : G, (grpConv μ ν z) ^ 2 =
      (K : ℝ)⁻¹ * ∑ ξ : ZMod K,
        ‖∑ g : G, (μ g : ℂ) * cyclicMulChar e ξ g‖ ^ 2 *
          ‖∑ g : G, (ν g : ℂ) * cyclicMulChar e ξ g‖ ^ 2 := by
  let μA : ZMod K → ℝ := fun a => μ (e.symm (Multiplicative.ofAdd a))
  let νA : ZMod K → ℝ := fun a => ν (e.symm (Multiplicative.ofAdd a))
  let eqv : G ≃ ZMod K := e.toEquiv.trans Multiplicative.toAdd
  have hlhs : ∑ z : G, (grpConv μ ν z) ^ 2 = ∑ a : ZMod K, (addConvR K μA νA a) ^ 2 := by
    refine Fintype.sum_equiv eqv _ _ fun z => ?_
    congr 1
    unfold grpConv addConvR
    refine Fintype.sum_equiv eqv _ _ fun x => ?_
    have hx : e.symm (Multiplicative.ofAdd (eqv x)) = x := by simp [eqv]
    have hxz : e.symm (Multiplicative.ofAdd (eqv z - eqv x)) = x⁻¹ * z := by
      rw [sub_eq_add_neg, show Multiplicative.ofAdd (eqv z + -eqv x) =
          Multiplicative.ofAdd (eqv z) * (Multiplicative.ofAdd (eqv x))⁻¹ by rfl,
          map_mul, map_inv]
      simp [eqv, mul_comm]
    simp only [μA, νA, hx, hxz]
  have hft : ∀ (f : G → ℝ) (ξ : ZMod K),
      ∑ g : G, (f g : ℂ) * cyclicMulChar e ξ g =
        probAddFT K (fun a => (f (e.symm (Multiplicative.ofAdd a)) : ℂ)) ξ := by
    intro f ξ
    unfold probAddFT cyclicMulChar
    refine Fintype.sum_equiv eqv _ _ fun g => ?_
    simp [eqv]
  rw [hlhs, addConvR_energy_eq_parseval]
  congr 1
  exact Finset.sum_congr rfl fun ξ _ => by rw [hft μ ξ, hft ν ξ]

/-- Existence of a cyclic isomorphism `(ZMod (p^M))ˣ ≃* Multiplicative (ZMod (φ(p^M)))`
for every odd prime `p ≥ 3` and `M ≥ 1`. -/
theorem exists_units_equiv_multiplicative_zmod {p M : ℕ} [NeZero (p ^ M)]
    (hp : p.Prime) (hp_odd : p ≠ 2) (_hM : 1 ≤ M) :
    Nonempty ((ZMod (p ^ M))ˣ ≃* Multiplicative (ZMod (Nat.totient (p ^ M)))) := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic (ZMod (p ^ M))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp_odd M
  have hcard : Nat.card (ZMod (p ^ M))ˣ = Nat.card (Multiplicative (ZMod (Nat.totient (p ^ M)))) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have : NeZero (Nat.totient (p ^ M)) := ⟨(Nat.totient_pos.mpr (pow_pos hp.pos M)).ne'⟩
  have : IsCyclic (Multiplicative (ZMod (Nat.totient (p ^ M)))) := inferInstance
  exact ⟨mulEquivOfCyclicCardEq hcard⟩

/-- Exact multiplicative Parseval energy identity on `(ZMod (p^M))ˣ` for odd primes `p ≥ 3`. -/
theorem mulConvU_energy_eq_parseval {p M : ℕ} [NeZero (p ^ M)]
    (hp : p.Prime) (hp_odd : p ≠ 2) (hM : 1 ≤ M)
    (μ ν : (ZMod (p ^ M))ˣ → ℝ) :
    let K := Nat.totient (p ^ M)
    haveI : NeZero K := ⟨(Nat.totient_pos.mpr (pow_pos hp.pos M)).ne'⟩
    ∃ e : (ZMod (p ^ M))ˣ ≃* Multiplicative (ZMod K),
      ∑ z : (ZMod (p ^ M))ˣ, (mulConvU (p ^ M) μ ν z) ^ 2 =
        (K : ℝ)⁻¹ * ∑ ξ : ZMod K,
          ‖∑ g : (ZMod (p ^ M))ˣ, (μ g : ℂ) * cyclicMulChar e ξ g‖ ^ 2 *
            ‖∑ g : (ZMod (p ^ M))ˣ, (ν g : ℂ) * cyclicMulChar e ξ g‖ ^ 2 := by
  dsimp only
  have : NeZero (Nat.totient (p ^ M)) := ⟨(Nat.totient_pos.mpr (pow_pos hp.pos M)).ne'⟩
  obtain ⟨e⟩ := exists_units_equiv_multiplicative_zmod (p := p) (M := M) hp hp_odd hM
  exact ⟨e, grpConv_energy_eq_parseval_of_equiv_zmod e μ ν⟩

/-! ## 4. Exact Extremal Monotonicity on Any Finite Group -/

/-- **Extremal Lower Monotonicity:** If `m ≤ μ(x)` for all `x`, `ν ≥ 0`, and `∑ ν = 1`,
then `m ≤ (μ * ν)(z)` for every `z ∈ G`. -/
theorem grpConv_le_of_forall_le {G : Type*} [Fintype G] [Group G]
    {μ ν : G → ℝ} {m : ℝ} (hμ : ∀ x, m ≤ μ x)
    (hν : ∀ x, 0 ≤ ν x) (hsum : ∑ x : G, ν x = 1) (z : G) :
    m ≤ grpConv μ ν z := by
  unfold grpConv
  have h1 : ∑ x : G, m * ν (x⁻¹ * z) ≤ ∑ x : G, μ x * ν (x⁻¹ * z) :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hμ x) (hν _)
  have h2 : ∑ x : G, m * ν (x⁻¹ * z) = m := by
    rw [← Finset.mul_sum]
    have hinv : ∑ x : G, ν (x⁻¹ * z) = ∑ y : G, ν y :=
      Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulRight z)) ν
    rw [hinv, hsum, mul_one]
  linarith

/-- **Extremal Upper Monotonicity:** If `μ(x) ≤ M` for all `x`, `ν ≥ 0`, and `∑ ν = 1`,
then `(μ * ν)(z) ≤ M` for every `z ∈ G`. -/
theorem grpConv_le_upper {G : Type*} [Fintype G] [Group G]
    {μ ν : G → ℝ} {M : ℝ} (hμ : ∀ x, μ x ≤ M)
    (hν : ∀ x, 0 ≤ ν x) (hsum : ∑ x : G, ν x = 1) (z : G) :
    grpConv μ ν z ≤ M := by
  unfold grpConv
  have h1 : ∑ x : G, μ x * ν (x⁻¹ * z) ≤ ∑ x : G, M * ν (x⁻¹ * z) :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hμ x) (hν _)
  have h2 : ∑ x : G, M * ν (x⁻¹ * z) = M := by
    rw [← Finset.mul_sum]
    have hinv : ∑ x : G, ν (x⁻¹ * z) = ∑ y : G, ν y :=
      Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulRight z)) ν
    rw [hinv, hsum, mul_one]
  linarith

/-- `min_x μ(x) ≤ min_x (μ *_{mul} ν)(x)` and `max_x (μ *_{mul} ν)(x) ≤ max_x μ(x)`
on `(ZMod N)ˣ` (in particular for `ν = μ`, explaining why `d_max(ν^{*2}) ≤ d_max(ν)`). -/
theorem mulConvU_extremal_monotonicity {N : ℕ} [NeZero N]
    (μ ν : (ZMod N)ˣ → ℝ) (hν : ∀ x, 0 ≤ ν x) (hsum : ∑ x : (ZMod N)ˣ, ν x = 1) :
    Finset.univ.inf' Finset.univ_nonempty μ ≤
        Finset.univ.inf' Finset.univ_nonempty (mulConvU N μ ν) ∧
      Finset.univ.sup' Finset.univ_nonempty (mulConvU N μ ν) ≤
        Finset.univ.sup' Finset.univ_nonempty μ := by
  constructor
  · refine Finset.le_inf' _ _ fun z _ => ?_
    exact grpConv_le_of_forall_le (fun x => Finset.inf'_le μ (Finset.mem_univ x)) hν hsum z
  · refine Finset.sup'_le _ _ fun z _ => ?_
    exact grpConv_le_upper (fun x => Finset.le_sup' μ (Finset.mem_univ x)) hν hsum z

/-- Additive extremal monotonicity on `ZMod N`. -/
theorem addConvR_extremal_monotonicity {N : ℕ} [NeZero N]
    (μ ν : ZMod N → ℝ) (hν : ∀ x, 0 ≤ ν x) (hsum : ∑ x : ZMod N, ν x = 1) :
    Finset.univ.inf' Finset.univ_nonempty μ ≤
        Finset.univ.inf' Finset.univ_nonempty (addConvR N μ ν) ∧
      Finset.univ.sup' Finset.univ_nonempty (addConvR N μ ν) ≤
        Finset.univ.sup' Finset.univ_nonempty μ := by
  have hconv : ∀ z : ZMod N,
      addConvR N μ ν z = grpConv (G := Multiplicative (ZMod N))
        (fun a => μ a.toAdd) (fun a => ν a.toAdd) (Multiplicative.ofAdd z) := fun z => by
    unfold addConvR grpConv
    refine Fintype.sum_equiv Multiplicative.ofAdd _ _ fun x => ?_
    simp [sub_eq_add_neg, add_comm]
  have hsumM : ∑ x : Multiplicative (ZMod N), ν x.toAdd = 1 :=
    (Fintype.sum_equiv Multiplicative.toAdd _ _ fun _ => rfl).trans hsum
  constructor
  · refine Finset.le_inf' _ _ fun z _ => ?_
    rw [hconv z]
    exact grpConv_le_of_forall_le (G := Multiplicative (ZMod N))
      (fun x => Finset.inf'_le μ (Finset.mem_univ x.toAdd)) (fun x => hν x.toAdd) hsumM _
  · refine Finset.sup'_le _ _ fun z _ => ?_
    rw [hconv z]
    exact grpConv_le_upper (G := Multiplicative (ZMod N))
      (fun x => Finset.le_sup' μ (Finset.mem_univ x.toAdd)) (fun x => hν x.toAdd) hsumM _

/-! ## 5. Exact Additive Lower Bound on Units (Reusing `SB #694`) -/

/-- **Exact Additive Self-Convolution Lower Bound on Units:**
For every odd prime `p ≥ 3`, `M ≥ 1`, non-negative `μ : ZMod (p^M) → ℝ`, and `0 ≤ m` with
`m ≤ μ(u)` for all `u ∈ unitGroupFinset p M`, every residue `s : ZMod (p^M)` satisfies
`(p - 2) * p^(M - 1) * m^2 ≤ (μ *_{add} μ)(s)`. -/
theorem addConvR_unit_lower_bound {p M : ℕ} [NeZero (p ^ M)]
    (hp : p.Prime) (hp3 : 3 ≤ p) (hM : 1 ≤ M)
    {μ : ZMod (p ^ M) → ℝ} {m : ℝ} (hμ : ∀ x, 0 ≤ μ x) (hm : 0 ≤ m)
    (hunit : ∀ u ∈ unitGroupFinset p M, m ≤ μ u) (s : ZMod (p ^ M)) :
    ((p - 2 : ℕ) : ℝ) * (p : ℝ) ^ (M - 1) * m ^ 2 ≤ addConvR (p ^ M) μ μ s := by
  let S := (unitGroupFinset p M ×ˢ unitGroupFinset p M).filter fun ab => ab.1 + ab.2 = s
  have hcard : (p - 2) * p ^ (M - 1) ≤ S.card := by
    have hrep := addRepCount_unitGroupFinset (p := p) (M := M) hp hp3 hM s
    change S.card = _ at hrep
    rw [hrep]
    split_ifs
    · calc (p - 2) * p ^ (M - 1) ≤ (p - 1) * p ^ (M - 1) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = p ^ (M - 1) * (p - 1) := mul_comm _ _
    · rw [mul_comm]
  have hsum_eq : addConvR (p ^ M) μ μ s =
      ∑ ab ∈ (Finset.univ ×ˢ Finset.univ).filter (fun ab : ZMod (p ^ M) × ZMod (p ^ M) => ab.1 + ab.2 = s),
        μ ab.1 * μ ab.2 := by
    unfold addConvR
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (s - x)]
    · simp
    · intro y _ hy
      have hne : x + y ≠ s := fun h => hy (eq_sub_of_add_eq' h)
      simp [hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hsub : S ⊆ (Finset.univ ×ˢ Finset.univ).filter (fun ab : ZMod (p ^ M) × ZMod (p ^ M) => ab.1 + ab.2 = s) :=
    Finset.filter_subset_filter _ (Finset.product_subset_product (Finset.subset_univ _) (Finset.subset_univ _))
  calc ((p - 2 : ℕ) : ℝ) * (p : ℝ) ^ (M - 1) * m ^ 2
      ≤ (S.card : ℝ) * m ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg m)
        exact_mod_cast hcard
    _ = ∑ _ab ∈ S, m ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ ab ∈ S, μ ab.1 * μ ab.2 := Finset.sum_le_sum fun ⟨a, b⟩ hab => by
        simp only [S, Finset.mem_filter, Finset.mem_product] at hab
        rw [sq]
        exact mul_le_mul (hunit a hab.1.1) (hunit b hab.1.2) hm (hμ a)
    _ ≤ ∑ ab ∈ (Finset.univ ×ˢ Finset.univ).filter (fun ab : ZMod (p ^ M) × ZMod (p ^ M) => ab.1 + ab.2 = s),
          μ ab.1 * μ ab.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun ab _ _ => mul_nonneg (hμ ab.1) (hμ ab.2)
    _ = addConvR (p ^ M) μ μ s := hsum_eq.symm

end

end CollatzAnalytic.KrasikovSelfConvProjectionAndCharFactorisationBase

-- APAF Bioinformatics | KrasikovSelfConvProjectionAndCharFactorisationBase.lean | Approved | 2026-12-27
