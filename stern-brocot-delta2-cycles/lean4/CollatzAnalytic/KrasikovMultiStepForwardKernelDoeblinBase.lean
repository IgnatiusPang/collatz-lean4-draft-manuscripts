/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovReversibleStationaryChainCheegerBase
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# Multi-Step Forward Kernel Gram Matrix, Doeblin Monotonicity, & Disjoint-Support Contrast (`SB #711` Base)

Unconditional, non-closing Side-A finite-state Markov-chain spectral and data-processing
algebra using pure `Finset` sums and reusing `SB #710` Base directly
(`collatz_conjecture_closed = false`; zero `MeasureTheory`, zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero legacy hub imports, zero private
helper clones).
-/

namespace CollatzAnalytic.KrasikovMultiStepForwardKernelDoeblinBase

open scoped BigOperators
open CollatzAnalytic.KrasikovReversibleStationaryChainCheegerBase

section Defs
variable {α β : Type*} [Fintype α] [Fintype β]

noncomputable def gramMatrix (νd : β → ℝ) (ν : α → ℝ) (r : β → α → ℝ) (a b : β) : ℝ :=
  Real.sqrt (νd a * νd b) * ∑ y : α, r a y * r b y / ν y
noncomputable def gramTrace (νd : β → ℝ) (ν : α → ℝ) (r : β → α → ℝ) : ℝ :=
  ∑ a : β, gramMatrix νd ν r a a
noncomputable def gramQuad (νd : β → ℝ) (ν : α → ℝ) (r : β → α → ℝ) (c : β → ℝ) : ℝ :=
  ∑ a : β, ∑ b : β, c a * gramMatrix νd ν r a b * c b
noncomputable def gramSynth (νd : β → ℝ) (ν : α → ℝ) (r : β → α → ℝ) (c : β → ℝ) (y : α) : ℝ :=
  ∑ a : β, c a * Real.sqrt (νd a) * (r a y / ν y)
noncomputable def gramAnal (νd : β → ℝ) (r : β → α → ℝ) (g : α → ℝ) (a : β) : ℝ :=
  Real.sqrt (νd a) * ∑ y : α, r a y * g y
def meanZeroUnitSet (νd : β → ℝ) : Set (β → ℝ) :=
  {c : β → ℝ | (∑ a : β, c a * Real.sqrt (νd a) = 0) ∧ (∑ a : β, c a ^ 2 = 1)}
noncomputable def sigma2Sq (νd : β → ℝ) (ν : α → ℝ) (r : β → α → ℝ) : ℝ :=
  sSup {q : ℝ | ∃ c ∈ meanZeroUnitSet νd, q = gramQuad νd ν r c}
noncomputable def chiSq (μ ν : α → ℝ) : ℝ := ∑ y : α, (μ y - ν y) ^ 2 / ν y
noncomputable def densityRatio (ν : α → ℝ) (r : β → α → ℝ) (a : β) (y : α) : ℝ := r a y / ν y
noncomputable def doeblinFloor [Nonempty α] [Nonempty β] (ν : α → ℝ) (r : β → α → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun p : β × α => densityRatio ν r p.1 p.2)
noncomputable def envCeil [Nonempty α] [Nonempty β] (ν : α → ℝ) (r : β → α → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : β × α => densityRatio ν r p.1 p.2)
noncomputable def ratioOsc [Nonempty α] (ν : α → ℝ) (r : β → α → ℝ) (a : β) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun y : α => densityRatio ν r a y) -
    Finset.univ.inf' Finset.univ_nonempty (fun y : α => densityRatio ν r a y)
noncomputable def maxRatioOsc [Nonempty α] [Nonempty β] (ν : α → ℝ) (r : β → α → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a : β => ratioOsc ν r a)
noncomputable def logRatioOsc [Nonempty α] (ν : α → ℝ) (r : β → α → ℝ) (a : β) : ℝ :=
  Real.log (Finset.univ.sup' Finset.univ_nonempty (fun y : α => densityRatio ν r a y) /
    Finset.univ.inf' Finset.univ_nonempty (fun y : α => densityRatio ν r a y))
noncomputable def maxLogRatioOsc [Nonempty α] [Nonempty β] (ν : α → ℝ) (r : β → α → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a : β => logRatioOsc ν r a)
noncomputable def backKernel {α₁ α₂ : Type*}
    (νp : α₁ → ℝ) (νc : α₂ → ℝ) (Qt : α₁ → α₂ → ℝ) (y : α₂) (u : α₁) : ℝ :=
  νp u * Qt u y / νc y
end Defs

/-! ## 1. Gram Matrix Factorisation, Spectral Parity, & `χ²` Trace Identity -/
section GramAlgebra
variable {α β : Type*} [Fintype α] [Fintype β]

omit [Fintype β] in
lemma gramMatrix_symm (νd : β → ℝ) (ν : α → ℝ) (r : β → α → ℝ) (a b : β) :
    gramMatrix νd ν r a b = gramMatrix νd ν r b a := by
  unfold gramMatrix; rw [mul_comm (νd a) (νd b)]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)

lemma l2Inner_gramSynth_eq (νd : β → ℝ) {ν : α → ℝ} (hν : ∀ y, 0 < ν y)
    (r : β → α → ℝ) (c : β → ℝ) (g : α → ℝ) :
    l2Inner ν (gramSynth νd ν r c) g = ∑ a : β, c a * gramAnal νd r g a := by
  unfold l2Inner gramSynth gramAnal
  have h1 : ∀ y : α, ν y * (∑ a : β, c a * Real.sqrt (νd a) * (r a y / ν y)) * g y =
      ∑ a : β, c a * Real.sqrt (νd a) * (r a y * g y) := fun y => by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by field_simp [(hν y).ne']
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

lemma gramAnal_gramSynth_eq_matVec {νd : β → ℝ} (hνd : ∀ a, 0 ≤ νd a)
    (ν : α → ℝ) (r : β → α → ℝ) (c : β → ℝ) (a : β) :
    gramAnal νd r (gramSynth νd ν r c) a = matVec (gramMatrix νd ν r) c a := by
  unfold gramAnal gramSynth matVec gramMatrix
  calc Real.sqrt (νd a) * ∑ y : α, r a y * ∑ b : β, c b * Real.sqrt (νd b) * (r b y / ν y)
      = Real.sqrt (νd a) * ∑ b : β, ∑ y : α, c b * Real.sqrt (νd b) * (r a y * r b y / ν y) := by
          congr 1; rw [← Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ b : β, Real.sqrt (νd a * νd b) * (∑ y : α, r a y * r b y / ν y) * c b := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.mul_sum, Real.sqrt_mul (hνd a)]; ring

lemma gramQuad_eq_l2NormSq {νd : β → ℝ} (hνd : ∀ a, 0 ≤ νd a)
    {ν : α → ℝ} (hν : ∀ y, 0 < ν y) (r : β → α → ℝ) (c : β → ℝ) :
    gramQuad νd ν r c = l2NormSq ν (gramSynth νd ν r c) := by
  rw [← l2Inner_self_eq_l2NormSq, l2Inner_gramSynth_eq νd hν r c (gramSynth νd ν r c)]
  unfold gramQuad; refine Finset.sum_congr rfl fun a _ => ?_
  rw [gramAnal_gramSynth_eq_matVec hνd ν r c a]; unfold matVec
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

lemma gramQuad_nonneg {νd : β → ℝ} (hνd : ∀ a, 0 ≤ νd a)
    {ν : α → ℝ} (hν : ∀ y, 0 < ν y) (r : β → α → ℝ) (c : β → ℝ) : 0 ≤ gramQuad νd ν r c := by
  rw [gramQuad_eq_l2NormSq hνd hν r c]; exact l2NormSq_nonneg fun y => (hν y).le

/-- Factorisation of `P* P` through `β`: `(P* P g)(y) = (U (V g))(y)`. -/
theorem revSymKernel_matVec_eq_gramSynth_gramAnal [DecidableEq β]
    {P : α → α → ℝ} {ν : α → ℝ} (hν : ∀ y, 0 < ν y)
    (π : α → β) (r : β → α → ℝ) (hfac : ∀ x y, P x y = r (π x) y) (g : α → ℝ) (y : α) :
    matVec (revSymKernel P ν) g y =
      gramSynth (fibreMass ν π) ν r (gramAnal (fibreMass ν π) r g) y := by
  have hνd_nn : ∀ a : β, 0 ≤ fibreMass ν π a := fun _ => Finset.sum_nonneg fun x _ => (hν x).le
  have hK : ∀ z : α, revSymKernel P ν y z =
      ∑ a : β, fibreMass ν π a * (r a y / ν y) * r a z := fun z => by
    unfold revSymKernel matMul adjKernel
    have hrew : ∑ x : α, ν x / ν y * P x y * P x z =
        ∑ x : α, ν x * ((r (π x) y / ν y) * r (π x) z) :=
      Finset.sum_congr rfl fun x _ => by rw [hfac x y, hfac x z]; ring
    rw [hrew, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := π) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun _ _ => ?_
    unfold fibreMass; rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]; ring
  unfold matVec gramSynth gramAnal; simp_rw [hK, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc ∑ z : α, fibreMass ν π a * (r a y / ν y) * r a z * g z
      = fibreMass ν π a * (r a y / ν y) * ∑ z : α, r a z * g z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = Real.sqrt (fibreMass ν π a) * (∑ z : α, r a z * g z) *
          Real.sqrt (fibreMass ν π a) * (r a y / ν y) := by
          linear_combination -(Real.mul_self_sqrt (hνd_nn a)) * (r a y / ν y) * ∑ z : α, r a z * g z

/-- Exact rank upper bound: the range of `g ↦ P g` has dimension at most `|β|`. -/
theorem factor_matVec_finrank_le
    {P : α → α → ℝ} (π : α → β) (r : β → α → ℝ) (hfac : ∀ x y, P x y = r (π x) y) :
    let T : (α → ℝ) →ₗ[ℝ] (α → ℝ) :=
      { toFun := matVec P
        map_add' := fun g₁ g₂ => funext fun x => by
          unfold matVec; simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun s g => funext fun x => by
          unfold matVec; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring }
    Module.finrank ℝ (LinearMap.range T) ≤ Fintype.card β := by
  intro T
  let L : (β → ℝ) →ₗ[ℝ] (α → ℝ) :=
    { toFun := fun v x => v (π x), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let R : (α → ℝ) →ₗ[ℝ] (β → ℝ) :=
    { toFun := fun g a => ∑ y : α, r a y * g y
      map_add' := fun g₁ g₂ => funext fun a => by
        simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun s g => funext fun a => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  have hcomp : T = L.comp R := LinearMap.ext fun g => funext fun x =>
    Finset.sum_congr rfl fun y _ => by rw [hfac x y]
  calc Module.finrank ℝ (LinearMap.range T)
      ≤ Module.finrank ℝ (LinearMap.range L) :=
          Submodule.finrank_mono (by rw [hcomp]; exact LinearMap.range_comp_le_range R L)
    _ ≤ Module.finrank ℝ (β → ℝ) := LinearMap.finrank_range_le L
    _ = Fintype.card β := Module.finrank_pi ℝ

/-- Exact nonzero-eigenvalue spectral parity between `P* P` on `L²(ν)` and `G` on `ℝ^β`. -/
theorem spectral_parity_iff [DecidableEq β]
    {P : α → α → ℝ} {ν : α → ℝ} (hν : ∀ y, 0 < ν y)
    (π : α → β) (r : β → α → ℝ) (hfac : ∀ x y, P x y = r (π x) y) {lam : ℝ} (hlam : lam ≠ 0) :
    (∃ g : α → ℝ, g ≠ 0 ∧ ∀ y, matVec (revSymKernel P ν) g y = lam * g y) ↔
    (∃ c : β → ℝ, c ≠ 0 ∧ ∀ a, matVec (gramMatrix (fibreMass ν π) ν r) c a = lam * c a) := by
  have hνd_nn : ∀ a : β, 0 ≤ fibreMass ν π a := fun _ => Finset.sum_nonneg fun x _ => (hν x).le
  constructor
  · rintro ⟨g, hg_ne, heig⟩; refine ⟨gramAnal (fibreMass ν π) r g, ?_, ?_⟩
    · intro h0; apply hg_ne; funext y
      have hy := heig y; rw [revSymKernel_matVec_eq_gramSynth_gramAnal hν π r hfac g y, h0] at hy
      have hz : gramSynth (fibreMass ν π) ν r 0 y = 0 := by unfold gramSynth; simp
      rw [hz] at hy; exact (mul_eq_zero.mp hy.symm).resolve_left hlam
    · intro a; rw [← gramAnal_gramSynth_eq_matVec hνd_nn ν r (gramAnal (fibreMass ν π) r g) a]
      rw [show gramSynth (fibreMass ν π) ν r (gramAnal (fibreMass ν π) r g) = fun y => lam * g y from
        funext fun y => by rw [← revSymKernel_matVec_eq_gramSynth_gramAnal hν π r hfac g y, heig y]]
      unfold gramAnal
      simp_rw [show ∀ y, r a y * (lam * g y) = lam * (r a y * g y) from fun _ => by ring,
        ← Finset.mul_sum]; ring
  · rintro ⟨c, hc_ne, heig⟩; refine ⟨gramSynth (fibreMass ν π) ν r c, ?_, ?_⟩
    · intro h0; apply hc_ne; funext a
      have ha := heig a; rw [← gramAnal_gramSynth_eq_matVec hνd_nn ν r c a, h0] at ha
      have hz : gramAnal (fibreMass ν π) r 0 a = 0 := by unfold gramAnal; simp
      rw [hz] at ha; exact (mul_eq_zero.mp ha.symm).resolve_left hlam
    · intro y; rw [revSymKernel_matVec_eq_gramSynth_gramAnal hν π r hfac _ y]
      rw [show gramAnal (fibreMass ν π) r (gramSynth (fibreMass ν π) ν r c) = fun a => lam * c a from
        funext fun a => by rw [gramAnal_gramSynth_eq_matVec hνd_nn ν r c a, heig a]]
      unfold gramSynth
      simp_rw [show ∀ a, lam * c a * Real.sqrt (fibreMass ν π a) * (r a y / ν y) =
          lam * (c a * Real.sqrt (fibreMass ν π a) * (r a y / ν y)) from fun _ => by ring,
        ← Finset.mul_sum]

lemma l2Mean_eq_sum_gramAnal_mul_sqrtNu {νd : β → ℝ} (hνd : ∀ a, 0 ≤ νd a)
    {ν : α → ℝ} {r : β → α → ℝ} (hmix : ∀ y, ∑ a : β, νd a * r a y = ν y) (g : α → ℝ) :
    l2Mean ν g = ∑ a : β, gramAnal νd r g a * Real.sqrt (νd a) := by
  unfold l2Mean gramAnal
  have h1 : ∀ a : β, Real.sqrt (νd a) * (∑ y : α, r a y * g y) * Real.sqrt (νd a) =
      ∑ y : α, νd a * r a y * g y := fun a => by
    rw [show Real.sqrt (νd a) * (∑ y : α, r a y * g y) * Real.sqrt (νd a) =
        (Real.sqrt (νd a) * Real.sqrt (νd a)) * ∑ y : α, r a y * g y by ring,
      Real.mul_self_sqrt (hνd a), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [h1]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_mul, hmix y]

lemma l2Mean_gramSynth_eq_orth (νd : β → ℝ) {ν : α → ℝ} (hν : ∀ y, 0 < ν y)
    {r : β → α → ℝ} (hrow : ∀ a, ∑ y : α, r a y = 1) (c : β → ℝ) :
    l2Mean ν (gramSynth νd ν r c) = ∑ a : β, c a * Real.sqrt (νd a) := by
  unfold l2Mean gramSynth
  have h1 : ∀ y : α, ν y * ∑ a : β, c a * Real.sqrt (νd a) * (r a y / ν y) =
      ∑ a : β, c a * Real.sqrt (νd a) * r a y := fun y => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by field_simp [(hν y).ne']
  simp_rw [h1]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum, hrow a, mul_one]

/-- `G` fixes the unit vector `√νd` with eigenvalue `1`. -/
theorem gramMatrix_fixes_sqrtNu {νd : β → ℝ} (hνd : ∀ a, 0 ≤ νd a)
    {ν : α → ℝ} (hν : ∀ y, 0 < ν y) {r : β → α → ℝ}
    (hrow : ∀ a, ∑ y : α, r a y = 1) (hmix : ∀ y, ∑ a : β, νd a * r a y = ν y) (a : β) :
    matVec (gramMatrix νd ν r) (fun b => Real.sqrt (νd b)) a = Real.sqrt (νd a) := by
  unfold matVec gramMatrix
  have h1 : ∀ b : β, Real.sqrt (νd a * νd b) * (∑ y : α, r a y * r b y / ν y) * Real.sqrt (νd b) =
      Real.sqrt (νd a) * ∑ y : α, r a y * (νd b * r b y) / ν y := fun b => by
    rw [Real.sqrt_mul (hνd a)]
    calc Real.sqrt (νd a) * Real.sqrt (νd b) * (∑ y : α, r a y * r b y / ν y) * Real.sqrt (νd b)
        = Real.sqrt (νd a) * ((Real.sqrt (νd b) * Real.sqrt (νd b)) *
            ∑ y : α, r a y * r b y / ν y) := by ring
      _ = Real.sqrt (νd a) * (νd b * ∑ y : α, r a y * r b y / ν y) := by
            rw [Real.mul_self_sqrt (hνd b)]
      _ = Real.sqrt (νd a) * ∑ y : α, r a y * (νd b * r b y) / ν y := by
            congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [h1, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have h2 : ∀ y : α, (∑ b : β, r a y * (νd b * r b y) / ν y) = r a y := fun y => by
    calc ∑ b : β, r a y * (νd b * r b y) / ν y
        = r a y * (∑ b : β, νd b * r b y) / ν y := by rw [Finset.mul_sum, Finset.sum_div]
      _ = r a y := by rw [hmix y]; field_simp [(hν y).ne']
  simp_rw [h2, hrow a, mul_one]

/-- Exact contraction bound `cᵀ G c ≤ ∑ c_a²` for any valid mixture kernel `r`. -/
theorem gramQuad_le_normSq {νd : β → ℝ} (hνd : ∀ a, 0 ≤ νd a)
    {ν : α → ℝ} (hν : ∀ y, 0 < ν y) {r : β → α → ℝ}
    (hr : ∀ a y, 0 ≤ r a y) (hrow : ∀ a, ∑ y : α, r a y = 1)
    (hmix : ∀ y, ∑ a : β, νd a * r a y = ν y) (c : β → ℝ) :
    gramQuad νd ν r c ≤ ∑ a : β, c a ^ 2 := by
  rw [gramQuad_eq_l2NormSq hνd hν r c]; unfold l2NormSq gramSynth
  have hpt : ∀ y : α, ν y * (∑ a : β, c a * Real.sqrt (νd a) * (r a y / ν y)) ^ 2 ≤
      ∑ a : β, c a ^ 2 * r a y := fun y => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset β)
      (fun a => Real.sqrt (νd a * r a y)) (fun a => c a * Real.sqrt (r a y))
    have hl : ∑ a : β, Real.sqrt (νd a * r a y) * (c a * Real.sqrt (r a y)) =
        ∑ a : β, c a * Real.sqrt (νd a) * r a y := Finset.sum_congr rfl fun a _ => by
      rw [Real.sqrt_mul (hνd a)]
      linear_combination c a * Real.sqrt (νd a) * (Real.mul_self_sqrt (hr a y))
    have hr1 : ∑ a : β, Real.sqrt (νd a * r a y) ^ 2 = ν y := by
      calc ∑ a : β, Real.sqrt (νd a * r a y) ^ 2 = ∑ a : β, νd a * r a y :=
              Finset.sum_congr rfl fun a _ => Real.sq_sqrt (mul_nonneg (hνd a) (hr a y))
        _ = ν y := hmix y
    have hr2 : ∑ a : β, (c a * Real.sqrt (r a y)) ^ 2 = ∑ a : β, c a ^ 2 * r a y :=
      Finset.sum_congr rfl fun a _ => by rw [mul_pow, Real.sq_sqrt (hr a y)]
    rw [hl, hr1, hr2] at hcs
    have hs : ∑ a : β, c a * Real.sqrt (νd a) * (r a y / ν y) =
        (∑ a : β, c a * Real.sqrt (νd a) * r a y) / ν y := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hs, show ν y * ((∑ a : β, c a * Real.sqrt (νd a) * r a y) / ν y) ^ 2 =
        (∑ a : β, c a * Real.sqrt (νd a) * r a y) ^ 2 / ν y by field_simp [(hν y).ne']]
    exact (div_le_iff₀ (hν y)).mpr (by linarith)
  calc ∑ y : α, ν y * (∑ a : β, c a * Real.sqrt (νd a) * (r a y / ν y)) ^ 2
      ≤ ∑ y : α, ∑ a : β, c a ^ 2 * r a y := Finset.sum_le_sum fun y _ => hpt y
    _ = ∑ a : β, c a ^ 2 * ∑ y : α, r a y := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
    _ = ∑ a : β, c a ^ 2 := by simp_rw [hrow, mul_one]

/-- Exact trace parity `Tr(G) = Tr(P* P)`. -/
theorem gramTrace_eq_revSymKernel_trace [DecidableEq β]
    {P : α → α → ℝ} {ν : α → ℝ} (hν : ∀ y, 0 < ν y)
    (π : α → β) (r : β → α → ℝ) (hfac : ∀ x y, P x y = r (π x) y) :
    gramTrace (fibreMass ν π) ν r = ∑ y : α, revSymKernel P ν y y := by
  have hνd_nn : ∀ a : β, 0 ≤ fibreMass ν π a := fun _ => Finset.sum_nonneg fun x _ => (hν x).le
  unfold gramTrace gramMatrix revSymKernel matMul adjKernel
  simp_rw [show ∀ a : β, Real.sqrt (fibreMass ν π a * fibreMass ν π a) *
      (∑ y : α, r a y * r a y / ν y) = ∑ y : α, fibreMass ν π a * (r a y * r a y / ν y) from
    fun a => by rw [Real.sqrt_mul_self (hνd_nn a), Finset.mul_sum]]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
  have hrew : ∑ x : α, ν x / ν y * P x y * P x y =
      ∑ x : α, ν x * (r (π x) y * r (π x) y / ν y) :=
    Finset.sum_congr rfl fun x _ => by rw [hfac x y]; ring
  rw [hrew, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := π) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun _ _ => ?_
  unfold fibreMass; rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]

/-- Exact `χ²` trace identity: `Tr(G) - 1 = ∑_a ν_d(a) χ²(r_a ‖ ν)`. -/
theorem gramTrace_sub_one_eq_weighted_chiSq {νd : β → ℝ} (hνd_nn : ∀ a, 0 ≤ νd a)
    (hνd_sum : ∑ a : β, νd a = 1) {ν : α → ℝ} (hν : ∀ y, 0 < ν y) (hν_sum : ∑ y : α, ν y = 1)
    {r : β → α → ℝ} (hrow : ∀ a, ∑ y : α, r a y = 1) :
    gramTrace νd ν r - 1 = ∑ a : β, νd a * chiSq (r a) ν := by
  have hchi : ∀ a : β, chiSq (r a) ν = (∑ y : α, r a y * r a y / ν y) - 1 := fun a => by
    unfold chiSq
    simp_rw [show ∀ y : α, (r a y - ν y) ^ 2 / ν y = r a y * r a y / ν y - 2 * r a y + ν y from
      fun y => by field_simp [(hν y).ne']; ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow a, hν_sum]; ring
  simp_rw [hchi, mul_sub, mul_one, Finset.sum_sub_distrib, hνd_sum]
  unfold gramTrace gramMatrix
  exact congrArg (· - 1) (Finset.sum_congr rfl fun a _ => by rw [Real.sqrt_mul_self (hνd_nn a)])

/-- Exact harmonic-mean normalisation `E_ν[H⁻¹] = 1` for `H(y) = |α| * ν(y)`. -/
theorem harmonicMean_inv_expect_eq_one [Nonempty α] {ν : α → ℝ} (hν : ∀ y, 0 < ν y) :
    ∑ y : α, ν y * ((Fintype.card α : ℝ) * ν y)⁻¹ = 1 := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc ∑ y : α, ν y * ((Fintype.card α : ℝ) * ν y)⁻¹ = ∑ _y : α, ((Fintype.card α : ℝ))⁻¹ :=
          Finset.sum_congr rfl fun y _ => by field_simp [(hν y).ne', hc]
    _ = 1 := by simp [hc]
end GramAlgebra

/-! ## 2. Exact Two-State (`p = 3, d = 1`) Closed Form for `σ₂²` -/
section TwoState
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

lemma card_two_gramQuad_eq {νd : β → ℝ} (hνd_pos : ∀ a, 0 < νd a)
    (hνd_sum : ∑ a : β, νd a = 1) {ν : α → ℝ} (hν : ∀ y, 0 < ν y)
    (r : β → α → ℝ) {a₁ a₂ : β} (hne : a₁ ≠ a₂) (huniv : (Finset.univ : Finset β) = {a₁, a₂})
    {c : β → ℝ} (horth : ∑ a : β, c a * Real.sqrt (νd a) = 0) (hunit : ∑ a : β, c a ^ 2 = 1) :
    gramQuad νd ν r c = νd a₁ * νd a₂ * ∑ y : α, (r a₁ y - r a₂ y) ^ 2 / ν y := by
  have hsum_eq : νd a₁ + νd a₂ = 1 := by rw [← Finset.sum_pair hne, ← huniv]; exact hνd_sum
  have horth2 : c a₁ * Real.sqrt (νd a₁) + c a₂ * Real.sqrt (νd a₂) = 0 := by rwa [huniv, Finset.sum_pair hne] at horth
  have hunit2 : c a₁ ^ 2 + c a₂ ^ 2 = 1 := by rwa [huniv, Finset.sum_pair hne] at hunit
  have hprod : (c a₁ * Real.sqrt (νd a₁)) ^ 2 = νd a₁ * νd a₂ := by
    have h2 : c a₁ ^ 2 * νd a₁ = c a₂ ^ 2 * νd a₂ := by
      have := congrArg (· ^ 2) (show c a₁ * Real.sqrt (νd a₁) = -(c a₂ * Real.sqrt (νd a₂)) by linarith)
      rwa [mul_pow, neg_sq, mul_pow, Real.sq_sqrt (hνd_pos a₁).le, Real.sq_sqrt (hνd_pos a₂).le] at this
    have h1 : c a₁ ^ 2 * (νd a₁ + νd a₂) = νd a₂ := by
      calc c a₁ ^ 2 * (νd a₁ + νd a₂) = c a₁ ^ 2 * νd a₁ + c a₁ ^ 2 * νd a₂ := by ring
        _ = c a₂ ^ 2 * νd a₂ + c a₁ ^ 2 * νd a₂ := by rw [h2]
        _ = (c a₁ ^ 2 + c a₂ ^ 2) * νd a₂ := by ring
        _ = νd a₂ := by rw [hunit2, one_mul]
    rw [hsum_eq, mul_one] at h1; rw [mul_pow, Real.sq_sqrt (hνd_pos a₁).le, h1, mul_comm]
  rw [gramQuad_eq_l2NormSq (fun a => (hνd_pos a).le) hν r c]; unfold l2NormSq gramSynth
  have hpt : ∀ y : α, ν y * (∑ a : β, c a * Real.sqrt (νd a) * (r a y / ν y)) ^ 2 =
      νd a₁ * νd a₂ * ((r a₁ y - r a₂ y) ^ 2 / ν y) := fun y => by
    rw [huniv, Finset.sum_pair hne,
      show c a₂ * Real.sqrt (νd a₂) = -(c a₁ * Real.sqrt (νd a₁)) by linarith,
      show c a₁ * Real.sqrt (νd a₁) * (r a₁ y / ν y) +
        -(c a₁ * Real.sqrt (νd a₁)) * (r a₂ y / ν y) =
        c a₁ * Real.sqrt (νd a₁) * ((r a₁ y - r a₂ y) / ν y) by ring,
      mul_pow, hprod]; field_simp [(hν y).ne']
  simp_rw [hpt, ← Finset.mul_sum]

/-- Exact `|β| = 2` (`p = 3, d = 1`) closed form for `σ₂²` and `Tr(G) - 1`. -/
theorem card_two_sigma2Sq_eq {νd : β → ℝ} (hνd_pos : ∀ a, 0 < νd a)
    (hνd_sum : ∑ a : β, νd a = 1) {ν : α → ℝ} (hν : ∀ y, 0 < ν y) (hν_sum : ∑ y : α, ν y = 1)
    {r : β → α → ℝ} (hrow : ∀ a, ∑ y : α, r a y = 1) (hmix : ∀ y, ∑ a : β, νd a * r a y = ν y)
    {a₁ a₂ : β} (hne : a₁ ≠ a₂) (huniv : (Finset.univ : Finset β) = {a₁, a₂}) :
    sigma2Sq νd ν r = νd a₁ * νd a₂ * ∑ y : α, (r a₁ y - r a₂ y) ^ 2 / ν y ∧
    gramTrace νd ν r - 1 = νd a₁ * νd a₂ * ∑ y : α, (r a₁ y - r a₂ y) ^ 2 / ν y := by
  have hsum_eq : νd a₁ + νd a₂ = 1 := by rw [← Finset.sum_pair hne, ← huniv]; exact hνd_sum
  have hset : {q : ℝ | ∃ c ∈ meanZeroUnitSet νd, q = gramQuad νd ν r c} =
      {νd a₁ * νd a₂ * ∑ y : α, (r a₁ y - r a₂ y) ^ 2 / ν y} := by
    ext q; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, meanZeroUnitSet]
    refine ⟨fun ⟨c, ⟨horth, hunit⟩, hq⟩ => hq.trans (card_two_gramQuad_eq hνd_pos hνd_sum hν r hne huniv horth hunit), fun hq => ?_⟩
    subst hq; let c : β → ℝ := fun a => if a = a₁ then Real.sqrt (νd a₂) else -Real.sqrt (νd a₁)
    have horth : ∑ a : β, c a * Real.sqrt (νd a) = 0 := by rw [huniv, Finset.sum_pair hne]; simp [c, hne.symm]; ring
    have hunit : ∑ a : β, c a ^ 2 = 1 := by rw [huniv, Finset.sum_pair hne]; simp [c, hne.symm, Real.sq_sqrt (hνd_pos a₁).le, Real.sq_sqrt (hνd_pos a₂).le]; linarith
    exact ⟨c, ⟨horth, hunit⟩, (card_two_gramQuad_eq hνd_pos hνd_sum hν r hne huniv horth hunit).symm⟩
  have htr : gramTrace νd ν r - 1 = νd a₁ * νd a₂ * ∑ y : α, (r a₁ y - r a₂ y) ^ 2 / ν y := by
    rw [gramTrace_sub_one_eq_weighted_chiSq (fun a => (hνd_pos a).le) hνd_sum hν hν_sum hrow,
      huniv, Finset.sum_pair hne]; unfold chiSq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hm : ν y = νd a₁ * r a₁ y + νd a₂ * r a₂ y := by
      have := hmix y; rw [huniv, Finset.sum_pair hne] at this; exact this.symm
    have hnum : νd a₁ * (r a₁ y - ν y) ^ 2 + νd a₂ * (r a₂ y - ν y) ^ 2 =
        νd a₁ * νd a₂ * (r a₁ y - r a₂ y) ^ 2 := by
      rw [hm,
        show r a₁ y - (νd a₁ * r a₁ y + νd a₂ * r a₂ y) = νd a₂ * (r a₁ y - r a₂ y) by
          linear_combination -hsum_eq * r a₁ y,
        show r a₂ y - (νd a₁ * r a₁ y + νd a₂ * r a₂ y) = -νd a₁ * (r a₁ y - r a₂ y) by
          linear_combination -hsum_eq * r a₂ y]
      linear_combination hsum_eq * (νd a₁ * νd a₂ * (r a₁ y - r a₂ y) ^ 2)
    field_simp [(hν y).ne']; linarith [hnum]
  exact ⟨by unfold sigma2Sq; rw [hset, csSup_singleton], htr⟩
end TwoState

/-! ## 3. Universal Data-Processing Monotonicity via Backward Kernel `backKernel` -/
section DataProcessing
variable {α₁ α₂ β : Type*} [Fintype α₁] [Fintype α₂] [Fintype β]

private lemma weighted_back_sq_le {B : α₂ → α₁ → ℝ} {νp : α₁ → ℝ} {νc : α₂ → ℝ}
    (hB_nn : ∀ y u, 0 ≤ B y u) (hB_row : ∀ y, ∑ u : α₁, B y u = 1)
    (hB_stat : ∀ u, ∑ y : α₂, νc y * B y u = νp u) (hνc_nn : ∀ y, 0 ≤ νc y) (f : α₁ → ℝ) :
    ∑ y : α₂, νc y * (∑ u : α₁, B y u * f u) ^ 2 ≤ ∑ u : α₁, νp u * f u ^ 2 := by
  have hrow_cs : ∀ y : α₂, (∑ u : α₁, B y u * f u) ^ 2 ≤ ∑ u : α₁, B y u * f u ^ 2 := fun y => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α₁)
      (fun u => Real.sqrt (B y u)) (fun u => Real.sqrt (B y u) * f u)
    have hl : ∑ u : α₁, Real.sqrt (B y u) * (Real.sqrt (B y u) * f u) = ∑ u : α₁, B y u * f u :=
      Finset.sum_congr rfl fun u _ => by rw [← mul_assoc, Real.mul_self_sqrt (hB_nn y u)]
    have hr1 : ∑ u : α₁, Real.sqrt (B y u) ^ 2 = 1 :=
      (Finset.sum_congr rfl fun u _ => Real.sq_sqrt (hB_nn y u)).trans (hB_row y)
    have hr2 : ∑ u : α₁, (Real.sqrt (B y u) * f u) ^ 2 = ∑ u : α₁, B y u * f u ^ 2 :=
      Finset.sum_congr rfl fun u _ => by rw [mul_pow, Real.sq_sqrt (hB_nn y u)]
    rwa [hl, hr1, hr2, one_mul] at hcs
  calc ∑ y : α₂, νc y * (∑ u : α₁, B y u * f u) ^ 2
      ≤ ∑ y : α₂, νc y * ∑ u : α₁, B y u * f u ^ 2 :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hrow_cs y) (hνc_nn y)
    _ = ∑ u : α₁, (∑ y : α₂, νc y * B y u) * f u ^ 2 := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ u : α₁, νp u * f u ^ 2 := by simp_rw [hB_stat]

omit [Fintype α₁] [Fintype α₂] [Fintype β] in
lemma backKernel_nonneg {νp : α₁ → ℝ} {νc : α₂ → ℝ} {Qt : α₁ → α₂ → ℝ}
    (hνp : ∀ u, 0 < νp u) (hνc : ∀ y, 0 < νc y) (hQt : ∀ u y, 0 ≤ Qt u y) (y : α₂) (u : α₁) :
    0 ≤ backKernel νp νc Qt y u := div_nonneg (mul_nonneg (hνp u).le (hQt u y)) (hνc y).le
omit [Fintype α₂] [Fintype β] in
lemma backKernel_row_sum {νp : α₁ → ℝ} {νc : α₂ → ℝ} {Qt : α₁ → α₂ → ℝ}
    (hνc : ∀ y, 0 < νc y) (hstat : ∀ y, ∑ u : α₁, νp u * Qt u y = νc y) (y : α₂) :
    ∑ u : α₁, backKernel νp νc Qt y u = 1 := by
  unfold backKernel; rw [← Finset.sum_div, hstat y, div_self (hνc y).ne']
omit [Fintype α₁] [Fintype β] in
lemma backKernel_stationary {νp : α₁ → ℝ} {νc : α₂ → ℝ} {Qt : α₁ → α₂ → ℝ}
    (hνc : ∀ y, 0 < νc y) (hrow : ∀ u, ∑ y : α₂, Qt u y = 1) (u : α₁) :
    ∑ y : α₂, νc y * backKernel νp νc Qt y u = νp u := by
  unfold backKernel
  calc ∑ y : α₂, νc y * (νp u * Qt u y / νc y) = ∑ y : α₂, νp u * Qt u y :=
          Finset.sum_congr rfl fun y _ => by field_simp [(hνc y).ne']
    _ = νp u := by rw [← Finset.mul_sum, hrow u, mul_one]
omit [Fintype α₂] [Fintype β] in
theorem densityRatio_eq_backKernel_avg {νp : α₁ → ℝ} {νc : α₂ → ℝ} {Qt : α₁ → α₂ → ℝ}
    {rp : β → α₁ → ℝ} {rc : β → α₂ → ℝ}
    (hνp : ∀ u, 0 < νp u) (hpush : ∀ a y, rc a y = ∑ u : α₁, rp a u * Qt u y) (a : β) (y : α₂) :
    densityRatio νc rc a y = ∑ u : α₁, backKernel νp νc Qt y u * densityRatio νp rp a u := by
  unfold densityRatio backKernel; rw [hpush a y, Finset.sum_div]
  exact Finset.sum_congr rfl fun u _ => by field_simp [(hνp u).ne']
omit [Fintype α₂] [Fintype β] in
private lemma backKernel_bounds {νp : α₁ → ℝ} {νc : α₂ → ℝ} {Qt : α₁ → α₂ → ℝ}
    {rp : β → α₁ → ℝ} {rc : β → α₂ → ℝ}
    (hνp : ∀ u, 0 < νp u) (hνc : ∀ y, 0 < νc y) (hQt : ∀ u y, 0 ≤ Qt u y)
    (hstat : ∀ y, ∑ u : α₁, νp u * Qt u y = νc y)
    (hpush : ∀ a y, rc a y = ∑ u : α₁, rp a u * Qt u y) (a : β) (y : α₂) :
    (∀ δ, (∀ u, δ ≤ densityRatio νp rp a u) → δ ≤ densityRatio νc rc a y) ∧
    (∀ U, (∀ u, densityRatio νp rp a u ≤ U) → densityRatio νc rc a y ≤ U) := by
  have hB := backKernel_nonneg hνp hνc hQt y
  have hrow := backKernel_row_sum hνc hstat y
  have havg := densityRatio_eq_backKernel_avg (νc := νc) hνp hpush a y
  exact ⟨fun δ hδ => by
      rw [havg]
      calc δ = ∑ u : α₁, backKernel νp νc Qt y u * δ := by rw [← Finset.sum_mul, hrow, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hδ u) (hB u),
    fun U hU => by
      rw [havg]
      calc _ ≤ ∑ u : α₁, backKernel νp νc Qt y u * U :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hU u) (hB u)
        _ = U := by rw [← Finset.sum_mul, hrow, one_mul]⟩

/-- Universal Doeblin floor bounds `δ ≤ 1 ≤ M` for any valid mixture kernel. -/
theorem doeblinFloor_le_one_le_envCeil [Nonempty α₁] [Nonempty β]
    {νd : β → ℝ} (hνd_nn : ∀ a, 0 ≤ νd a) (hνd_sum : ∑ a : β, νd a = 1)
    {ν : α₁ → ℝ} (hν : ∀ u, 0 < ν u) {r : β → α₁ → ℝ} (hmix : ∀ u, ∑ a : β, νd a * r a u = ν u) :
    doeblinFloor ν r ≤ 1 ∧ 1 ≤ envCeil ν r := by
  obtain ⟨u₀⟩ := ‹Nonempty α₁›
  have h1 : ∑ a : β, νd a * densityRatio ν r a u₀ = 1 := by
    unfold densityRatio
    calc ∑ a : β, νd a * (r a u₀ / ν u₀) = (∑ a : β, νd a * r a u₀) / ν u₀ := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 1 := by rw [hmix u₀, div_self (hν u₀).ne']
  refine ⟨?_, ?_⟩
  · calc doeblinFloor ν r = ∑ a : β, νd a * doeblinFloor ν r := by rw [← Finset.sum_mul, hνd_sum, one_mul]
      _ ≤ ∑ a : β, νd a * densityRatio ν r a u₀ := Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (Finset.inf'_le (f := fun p : β × α₁ => densityRatio ν r p.1 p.2)
              (Finset.mem_univ (a, u₀))) (hνd_nn a)
      _ = 1 := h1
  · calc (1 : ℝ) = ∑ a : β, νd a * densityRatio ν r a u₀ := h1.symm
      _ ≤ ∑ a : β, νd a * envCeil ν r := Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun p : β × α₁ => densityRatio ν r p.1 p.2)
              (Finset.mem_univ (a, u₀))) (hνd_nn a)
      _ = envCeil ν r := by rw [← Finset.sum_mul, hνd_sum, one_mul]

/-- Universal Doeblin floor, upper envelope, and oscillation monotonicity in one step. -/
theorem doeblin_env_osc_mono_step [Nonempty α₁] [Nonempty α₂] [Nonempty β]
    {νp : α₁ → ℝ} {νc : α₂ → ℝ} {Qt : α₁ → α₂ → ℝ} {rp : β → α₁ → ℝ} {rc : β → α₂ → ℝ}
    (hνp : ∀ u, 0 < νp u) (hνc : ∀ y, 0 < νc y) (hQt : ∀ u y, 0 ≤ Qt u y)
    (hstat : ∀ y, ∑ u : α₁, νp u * Qt u y = νc y)
    (hpush : ∀ a y, rc a y = ∑ u : α₁, rp a u * Qt u y) :
    doeblinFloor νp rp ≤ doeblinFloor νc rc ∧ envCeil νc rc ≤ envCeil νp rp ∧
    (∀ a, ratioOsc νc rc a ≤ ratioOsc νp rp a) ∧ maxRatioOsc νc rc ≤ maxRatioOsc νp rp := by
  have hd : doeblinFloor νp rp ≤ doeblinFloor νc rc :=
    Finset.le_inf' Finset.univ_nonempty _ fun p _ =>
      (backKernel_bounds hνp hνc hQt hstat hpush p.1 p.2).1 _ fun u =>
        Finset.inf'_le (f := fun q : β × α₁ => densityRatio νp rp q.1 q.2) (Finset.mem_univ (p.1, u))
  have hM : envCeil νc rc ≤ envCeil νp rp :=
    Finset.sup'_le Finset.univ_nonempty _ fun p _ =>
      (backKernel_bounds hνp hνc hQt hstat hpush p.1 p.2).2 _ fun u =>
        Finset.le_sup' (f := fun q : β × α₁ => densityRatio νp rp q.1 q.2) (Finset.mem_univ (p.1, u))
  have hosc : ∀ a, ratioOsc νc rc a ≤ ratioOsc νp rp a := fun a => by
    unfold ratioOsc
    have hi : Finset.univ.inf' Finset.univ_nonempty (fun u : α₁ => densityRatio νp rp a u) ≤
        Finset.univ.inf' Finset.univ_nonempty (fun y : α₂ => densityRatio νc rc a y) :=
      Finset.le_inf' Finset.univ_nonempty _ fun y _ =>
        (backKernel_bounds hνp hνc hQt hstat hpush a y).1 _ fun u =>
          Finset.inf'_le (f := fun u' : α₁ => densityRatio νp rp a u') (Finset.mem_univ u)
    have hs : Finset.univ.sup' Finset.univ_nonempty (fun y : α₂ => densityRatio νc rc a y) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun u : α₁ => densityRatio νp rp a u) :=
      Finset.sup'_le Finset.univ_nonempty _ fun y _ =>
        (backKernel_bounds hνp hνc hQt hstat hpush a y).2 _ fun u =>
          Finset.le_sup' (f := fun u' : α₁ => densityRatio νp rp a u') (Finset.mem_univ u)
    linarith
  exact ⟨hd, hM, hosc, Finset.sup'_le Finset.univ_nonempty _ fun a _ =>
    (hosc a).trans (Finset.le_sup' (f := fun a' : β => ratioOsc νp rp a') (Finset.mem_univ a))⟩

/-- Universal multiplicative log-oscillation monotonicity when `rp > 0`. -/
theorem logRatioOsc_anti_step [Nonempty α₁] [Nonempty α₂] [Nonempty β]
    {νp : α₁ → ℝ} {νc : α₂ → ℝ} {Qt : α₁ → α₂ → ℝ} {rp : β → α₁ → ℝ} {rc : β → α₂ → ℝ}
    (hνp : ∀ u, 0 < νp u) (hνc : ∀ y, 0 < νc y) (hQt : ∀ u y, 0 ≤ Qt u y)
    (hrp_pos : ∀ a u, 0 < rp a u) (hstat : ∀ y, ∑ u : α₁, νp u * Qt u y = νc y)
    (hpush : ∀ a y, rc a y = ∑ u : α₁, rp a u * Qt u y) :
    (∀ a, logRatioOsc νc rc a ≤ logRatioOsc νp rp a) ∧
    maxLogRatioOsc νc rc ≤ maxLogRatioOsc νp rp := by
  have hosc : ∀ a, logRatioOsc νc rc a ≤ logRatioOsc νp rp a := fun a => by
    unfold logRatioOsc
    set ip := Finset.univ.inf' Finset.univ_nonempty (fun u : α₁ => densityRatio νp rp a u)
    set sp := Finset.univ.sup' Finset.univ_nonempty (fun u : α₁ => densityRatio νp rp a u)
    set ic := Finset.univ.inf' Finset.univ_nonempty (fun y : α₂ => densityRatio νc rc a y)
    set sc := Finset.univ.sup' Finset.univ_nonempty (fun y : α₂ => densityRatio νc rc a y)
    have hip_pos : 0 < ip := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun u _ => div_pos (hrp_pos a u) (hνp u)
    have hi : ip ≤ ic := Finset.le_inf' Finset.univ_nonempty _ fun y _ =>
      (backKernel_bounds hνp hνc hQt hstat hpush a y).1 _ fun u =>
        Finset.inf'_le (f := fun u' : α₁ => densityRatio νp rp a u') (Finset.mem_univ u)
    have hs : sc ≤ sp := Finset.sup'_le Finset.univ_nonempty _ fun y _ =>
      (backKernel_bounds hνp hνc hQt hstat hpush a y).2 _ fun u =>
        Finset.le_sup' (f := fun u' : α₁ => densityRatio νp rp a u') (Finset.mem_univ u)
    have hic_pos : 0 < ic := lt_of_lt_of_le hip_pos hi
    obtain ⟨y₀⟩ := ‹Nonempty α₂›
    have hsc_pos : 0 < sc := lt_of_lt_of_le
      (lt_of_lt_of_le hic_pos (Finset.inf'_le (f := fun y : α₂ => densityRatio νc rc a y) (Finset.mem_univ y₀)))
      (Finset.le_sup' (f := fun y : α₂ => densityRatio νc rc a y) (Finset.mem_univ y₀))
    exact Real.log_le_log (div_pos hsc_pos hic_pos)
      (div_le_div₀ (hsc_pos.le.trans hs) hs hip_pos hi)
  exact ⟨hosc, Finset.sup'_le Finset.univ_nonempty _ fun a _ =>
    (hosc a).trans (Finset.le_sup' (f := fun a' : β => logRatioOsc νp rp a') (Finset.mem_univ a))⟩

/-- Loewner PSD data-processing monotonicity: `cᵀ G_cur c ≤ cᵀ G_prev c` for all `c : β → ℝ`. -/
theorem gramQuad_anti_step {νd : β → ℝ} (hνd : ∀ a, 0 ≤ νd a)
    {νp : α₁ → ℝ} {νc : α₂ → ℝ} {Qt : α₁ → α₂ → ℝ} {rp : β → α₁ → ℝ} {rc : β → α₂ → ℝ}
    (hνp : ∀ u, 0 < νp u) (hνc : ∀ y, 0 < νc y) (hQt : ∀ u y, 0 ≤ Qt u y)
    (hrow : ∀ u, ∑ y : α₂, Qt u y = 1) (hstat : ∀ y, ∑ u : α₁, νp u * Qt u y = νc y)
    (hpush : ∀ a y, rc a y = ∑ u : α₁, rp a u * Qt u y) (c : β → ℝ) :
    gramQuad νd νc rc c ≤ gramQuad νd νp rp c := by
  rw [gramQuad_eq_l2NormSq hνd hνc rc c, gramQuad_eq_l2NormSq hνd hνp rp c]
  have hsyn : ∀ y : α₂, gramSynth νd νc rc c y =
      ∑ u : α₁, backKernel νp νc Qt y u * gramSynth νd νp rp c u := fun y => by
    unfold gramSynth
    calc ∑ a : β, c a * Real.sqrt (νd a) * densityRatio νc rc a y
        = ∑ a : β, ∑ u : α₁, backKernel νp νc Qt y u *
            (c a * Real.sqrt (νd a) * densityRatio νp rp a u) :=
            Finset.sum_congr rfl fun a _ => by
              rw [densityRatio_eq_backKernel_avg hνp hpush a y, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ u : α₁, backKernel νp νc Qt y u * ∑ a : β, c a * Real.sqrt (νd a) * densityRatio νp rp a u := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
  unfold l2NormSq; simp_rw [hsyn]
  exact weighted_back_sq_le (backKernel_nonneg hνp hνc hQt) (backKernel_row_sum hνc hstat)
    (backKernel_stationary hνc hrow) (fun y => (hνc y).le) (gramSynth νd νp rp c)

/-- Per-state `χ²` and Gram trace data-processing monotonicity. -/
theorem chiSq_and_trace_anti_step {νd : β → ℝ} (hνd : ∀ a, 0 ≤ νd a)
    {νp : α₁ → ℝ} {νc : α₂ → ℝ} {Qt : α₁ → α₂ → ℝ} {rp : β → α₁ → ℝ} {rc : β → α₂ → ℝ}
    (hνp : ∀ u, 0 < νp u) (hνc : ∀ y, 0 < νc y) (hQt : ∀ u y, 0 ≤ Qt u y)
    (hrow : ∀ u, ∑ y : α₂, Qt u y = 1) (hstat : ∀ y, ∑ u : α₁, νp u * Qt u y = νc y)
    (hpush : ∀ a y, rc a y = ∑ u : α₁, rp a u * Qt u y) :
    (∀ a, chiSq (rc a) νc ≤ chiSq (rp a) νp) ∧ gramTrace νd νc rc ≤ gramTrace νd νp rp := by
  refine ⟨fun a => ?_, ?_⟩
  · unfold chiSq
    simp_rw [show ∀ y : α₂, (rc a y - νc y) ^ 2 / νc y = νc y * (densityRatio νc rc a y - 1) ^ 2 from
        fun y => by unfold densityRatio; field_simp [(hνc y).ne'],
      show ∀ u : α₁, (rp a u - νp u) ^ 2 / νp u = νp u * (densityRatio νp rp a u - 1) ^ 2 from
        fun u => by unfold densityRatio; field_simp [(hνp u).ne'],
      show ∀ y : α₂, densityRatio νc rc a y - 1 =
          ∑ u : α₁, backKernel νp νc Qt y u * (densityRatio νp rp a u - 1) from fun y => by
        rw [densityRatio_eq_backKernel_avg hνp hpush a y]
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, backKernel_row_sum hνc hstat y]]
    exact weighted_back_sq_le (backKernel_nonneg hνp hνc hQt) (backKernel_row_sum hνc hstat)
      (backKernel_stationary hνc hrow) (fun y => (hνc y).le) (fun u => densityRatio νp rp a u - 1)
  · classical
    refine Finset.sum_le_sum fun a _ => ?_
    let ea : β → ℝ := fun b => if b = a then 1 else 0
    have hq_c : gramQuad νd νc rc ea = gramMatrix νd νc rc a a := by unfold gramQuad; simp [ea]
    have hq_p : gramQuad νd νp rp ea = gramMatrix νd νp rp a a := by unfold gramQuad; simp [ea]
    rw [← hq_c, ← hq_p]
    exact gramQuad_anti_step hνd hνp hνc hQt hrow hstat hpush ea

lemma sigma2Sq_set_nonempty [Nonempty β] (h2 : 2 ≤ Fintype.card β)
    {νd : β → ℝ} (hνd_pos : ∀ a, 0 < νd a) (ν : α₁ → ℝ) (r : β → α₁ → ℝ) :
    {q : ℝ | ∃ c ∈ meanZeroUnitSet νd, q = gramQuad νd ν r c}.Nonempty := by
  classical
  have hex : ∃ a₁ a₂ : β, a₁ ≠ a₂ := by
    by_contra h; push Not at h; obtain ⟨a₀⟩ := ‹Nonempty β›
    have : (Finset.univ : Finset β) ⊆ {a₀} := fun b _ => Finset.mem_singleton.mpr (h b a₀)
    have := Finset.card_le_card this; simp at this; omega
  obtain ⟨a₁, a₂, hne⟩ := hex
  have hden : 0 < νd a₁ + νd a₂ := add_pos (hνd_pos a₁) (hνd_pos a₂)
  let s := Real.sqrt (νd a₁ + νd a₂)
  let c : β → ℝ := fun a =>
    if a = a₁ then Real.sqrt (νd a₂) / s else if a = a₂ then -Real.sqrt (νd a₁) / s else 0
  have hsub : ∀ a : β, a ∉ ({a₁, a₂} : Finset β) → c a = 0 := fun a ha => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha; simp [c, ha.1, ha.2]
  have horth : ∑ a : β, c a * Real.sqrt (νd a) = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ {a₁, a₂}) (fun a _ ha => by simp [hsub a ha]),
      Finset.sum_pair hne]; simp [c, hne.symm]; ring
  have hunit : ∑ a : β, c a ^ 2 = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ {a₁, a₂}) (fun a _ ha => by simp [hsub a ha]),
      Finset.sum_pair hne]
    simp only [c, ↓reduceIte, hne.symm, div_pow, neg_sq,
      Real.sq_sqrt (hνd_pos a₁).le, Real.sq_sqrt (hνd_pos a₂).le]
    have hs : s ^ 2 = νd a₁ + νd a₂ := Real.sq_sqrt hden.le
    rw [hs]; field_simp [hden.ne']; ring
  exact ⟨gramQuad νd ν r c, c, ⟨horth, hunit⟩, rfl⟩

/-- Exact Doeblin bound `σ₂² ≤ (1 - δ)² < 1` whenever `δ > 0` and `|β| ≥ 2`. -/
theorem sigma2Sq_le_one_sub_doeblin_sq [Nonempty α₁] [Nonempty β] (h2 : 2 ≤ Fintype.card β)
    {νd : β → ℝ} (hνd_pos : ∀ a, 0 < νd a) (hνd_sum : ∑ a : β, νd a = 1)
    {ν : α₁ → ℝ} (hν : ∀ u, 0 < ν u) {r : β → α₁ → ℝ}
    (hrow : ∀ a, ∑ u : α₁, r a u = 1) (hmix : ∀ u, ∑ a : β, νd a * r a u = ν u)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_le : δ ≤ doeblinFloor ν r) :
    0 ≤ sigma2Sq νd ν r ∧ sigma2Sq νd ν r ≤ (1 - δ) ^ 2 ∧ (1 - δ) ^ 2 < 1 := by
  have hδ1 : δ ≤ 1 := hδ_le.trans (doeblinFloor_le_one_le_envCeil (fun a => (hνd_pos a).le) hνd_sum hν hmix).1
  have hne := sigma2Sq_set_nonempty h2 hνd_pos ν r
  have hr_nn : ∀ a u, 0 ≤ r a u := fun a u =>
    ((le_div_iff₀ (hν u)).mp (hδ_le.trans
      (Finset.inf'_le (f := fun p : β × α₁ => densityRatio ν r p.1 p.2)
        (Finset.mem_univ (a, u))))).trans' (mul_nonneg hδ0.le (hν u).le)
  have hbdd : BddAbove {q : ℝ | ∃ c ∈ meanZeroUnitSet νd, q = gramQuad νd ν r c} :=
    ⟨1, by rintro _ ⟨c, ⟨_, hu⟩, rfl⟩
           exact (gramQuad_le_normSq (fun a => (hνd_pos a).le) hν hr_nn hrow hmix c).trans_eq hu⟩
  refine ⟨?_, ?_, by nlinarith⟩
  · obtain ⟨_, c₀, hc₀, rfl⟩ := hne
    exact (gramQuad_nonneg (fun a => (hνd_pos a).le) hν r c₀).trans (le_csSup hbdd ⟨c₀, hc₀, rfl⟩)
  · refine csSup_le hne ?_; rintro _ ⟨c, ⟨horth, hunit⟩, rfl⟩
    by_cases hδeq : δ = 1
    · subst hδeq
      have hreq : ∀ a u, r a u = ν u := fun a u => by
        have hge : ∀ a', ν u ≤ r a' u := fun a' => by
          simpa [densityRatio] using (le_div_iff₀ (hν u)).mp (hδ_le.trans
            (Finset.inf'_le (f := fun p : β × α₁ => densityRatio ν r p.1 p.2) (Finset.mem_univ (a', u))))
        by_contra hne_u
        have hlt := Finset.sum_lt_sum (fun a' _ => mul_le_mul_of_nonneg_left (hge a') (hνd_pos a').le)
          ⟨a, Finset.mem_univ _, mul_lt_mul_of_pos_left (lt_of_le_of_ne (hge a) (Ne.symm hne_u)) (hνd_pos a)⟩
        rw [← Finset.sum_mul, hνd_sum, one_mul, hmix u] at hlt; exact lt_irrefl _ hlt
      rw [gramQuad_eq_l2NormSq (fun a => (hνd_pos a).le) hν r c,
        show gramSynth νd ν r c = 0 from funext fun u => by
          unfold gramSynth
          calc ∑ a : β, c a * Real.sqrt (νd a) * (r a u / ν u) = ∑ a : β, c a * Real.sqrt (νd a) :=
                  Finset.sum_congr rfl fun a _ => by rw [hreq a u, div_self (hν u).ne', mul_one]
            _ = 0 := horth]
      unfold l2NormSq; simp
    · have h1m : 0 < 1 - δ := by linarith [lt_of_le_of_ne hδ1 hδeq]
      let s : β → α₁ → ℝ := fun a u => (r a u - δ * ν u) / (1 - δ)
      have hs_nn : ∀ a u, 0 ≤ s a u := fun a u => div_nonneg (sub_nonneg.mpr
        ((le_div_iff₀ (hν u)).mp (hδ_le.trans
          (Finset.inf'_le (f := fun p : β × α₁ => densityRatio ν r p.1 p.2) (Finset.mem_univ (a, u)))))) h1m.le
      have hν_sum : ∑ u : α₁, ν u = 1 := by
        calc ∑ u : α₁, ν u = ∑ u : α₁, ∑ a : β, νd a * r a u := Finset.sum_congr rfl fun u _ => (hmix u).symm
          _ = ∑ a : β, νd a * ∑ u : α₁, r a u := by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
          _ = 1 := by simp_rw [hrow, mul_one]; exact hνd_sum
      have hs_row : ∀ a, ∑ u : α₁, s a u = 1 := fun a => by
        dsimp only [s]; rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hrow a, hν_sum, mul_one, div_self h1m.ne']
      have hs_mix : ∀ u, ∑ a : β, νd a * s a u = ν u := fun u => by
        dsimp only [s]
        have hrew : ∑ a : β, νd a * ((r a u - δ * ν u) / (1 - δ)) =
            (∑ a : β, νd a * r a u - δ * ν u * ∑ a : β, νd a) / (1 - δ) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hrew, hmix u, hνd_sum, mul_one]; field_simp [h1m.ne']
      have hsyn : ∀ u, gramSynth νd ν r c u = (1 - δ) * gramSynth νd ν s c u := fun u => by
        unfold gramSynth
        calc ∑ a : β, c a * Real.sqrt (νd a) * (r a u / ν u)
            = ∑ a : β, (δ * (c a * Real.sqrt (νd a)) + (1 - δ) * (c a * Real.sqrt (νd a) * (s a u / ν u))) :=
                Finset.sum_congr rfl fun a _ => by dsimp only [s]; field_simp [h1m.ne', (hν u).ne']; ring
          _ = δ * (∑ a : β, c a * Real.sqrt (νd a)) + (1 - δ) * ∑ a : β, c a * Real.sqrt (νd a) * (s a u / ν u) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = (1 - δ) * ∑ a : β, c a * Real.sqrt (νd a) * (s a u / ν u) := by rw [horth]; ring
      rw [gramQuad_eq_l2NormSq (fun a => (hνd_pos a).le) hν r c,
        show l2NormSq ν (gramSynth νd ν r c) = (1 - δ) ^ 2 * gramQuad νd ν s c by
          rw [gramQuad_eq_l2NormSq (fun a => (hνd_pos a).le) hν s c]
          unfold l2NormSq; simp_rw [hsyn, mul_pow]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring]
      exact (mul_le_mul_of_nonneg_left
        (gramQuad_le_normSq (fun a => (hνd_pos a).le) hν hs_nn hs_row hs_mix c) (sq_nonneg _)).trans_eq
        (by rw [hunit, mul_one])

/-- Universal `σ₂²` data-processing monotonicity. -/
theorem sigma2Sq_anti_step [Nonempty β] (h2 : 2 ≤ Fintype.card β)
    {νd : β → ℝ} (hνd_pos : ∀ a, 0 < νd a)
    {νp : α₁ → ℝ} {νc : α₂ → ℝ} {Qt : α₁ → α₂ → ℝ} {rp : β → α₁ → ℝ} {rc : β → α₂ → ℝ}
    (hνp : ∀ u, 0 < νp u) (hνc : ∀ y, 0 < νc y) (hQt : ∀ u y, 0 ≤ Qt u y)
    (hrow : ∀ u, ∑ y : α₂, Qt u y = 1) (hrp_nn : ∀ a u, 0 ≤ rp a u)
    (hrp_row : ∀ a, ∑ u : α₁, rp a u = 1) (hmix_p : ∀ u, ∑ a : β, νd a * rp a u = νp u)
    (hstat : ∀ y, ∑ u : α₁, νp u * Qt u y = νc y)
    (hpush : ∀ a y, rc a y = ∑ u : α₁, rp a u * Qt u y) :
    sigma2Sq νd νc rc ≤ sigma2Sq νd νp rp := by
  have hbdd_p : BddAbove {q : ℝ | ∃ c ∈ meanZeroUnitSet νd, q = gramQuad νd νp rp c} :=
    ⟨1, by rintro _ ⟨c, ⟨_, hu⟩, rfl⟩
           exact (gramQuad_le_normSq (fun a => (hνd_pos a).le) hνp hrp_nn hrp_row hmix_p c).trans_eq hu⟩
  refine csSup_le (sigma2Sq_set_nonempty h2 hνd_pos νc rc) ?_; rintro _ ⟨c, hc, rfl⟩
  exact (gramQuad_anti_step (fun a => (hνd_pos a).le) hνp hνc hQt hrow hstat hpush c).trans
    (le_csSup hbdd_p ⟨c, hc, rfl⟩)
end DataProcessing

/-! ## 4. Abstract Disjoint-Support Contrast (`G = I`, `σ₂² = 1`, `δ = 0`) -/
section DisjointContrast
variable {α β : Type*} [Fintype α] [Fintype β]

theorem disjoint_support_contrast [DecidableEq β] [Nonempty α] [Nonempty β]
    (h2 : 2 ≤ Fintype.card β) {νd : β → ℝ} (hνd_pos : ∀ a, 0 < νd a)
    {ν : α → ℝ} (hν : ∀ y, 0 < ν y) {r : β → α → ℝ}
    (hr_nn : ∀ a y, 0 ≤ r a y) (hr_row : ∀ a, ∑ y : α, r a y = 1)
    (hmix : ∀ y, ∑ a : β, νd a * r a y = ν y)
    (hdisj : ∀ a b y, a ≠ b → r a y = 0 ∨ r b y = 0) :
    (∀ a b, gramMatrix νd ν r a b = if a = b then 1 else 0) ∧
    gramTrace νd ν r - 1 = (Fintype.card β : ℝ) - 1 ∧
    sigma2Sq νd ν r = 1 ∧ doeblinFloor ν r = 0 := by
  have hG : ∀ a b, gramMatrix νd ν r a b = if a = b then 1 else 0 := fun a b => by
    unfold gramMatrix; by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]; rw [Real.sqrt_mul_self (hνd_pos a).le, Finset.mul_sum]
      calc ∑ y : α, νd a * (r a y * r a y / ν y) = ∑ y : α, r a y := Finset.sum_congr rfl fun y _ => by
              by_cases hz : r a y = 0
              · simp [hz]
              · have hmy : ν y = νd a * r a y := by
                  rw [← hmix y]
                  exact Finset.sum_eq_single a (fun b _ hba => by simp [(hdisj b a y hba).resolve_right hz])
                    (fun h => absurd (Finset.mem_univ a) h)
                rw [hmy]; field_simp [(hνd_pos a).ne', hz]
        _ = 1 := hr_row a
    · simp only [hab, ↓reduceIte]
      have hz : ∑ y : α, r a y * r b y / ν y = 0 := Finset.sum_eq_zero fun y _ => by
        rcases hdisj a b y hab with ha | hb <;> simp [*]
      simp [hz]
  have hquad_eq : ∀ c : β → ℝ, gramQuad νd ν r c = ∑ a : β, c a ^ 2 := fun c => by
    unfold gramQuad; exact Finset.sum_congr rfl fun _ _ => by simp [hG, sq]
  have hsig : sigma2Sq νd ν r = 1 := by
    have hset : {q : ℝ | ∃ c ∈ meanZeroUnitSet νd, q = gramQuad νd ν r c} = {1} := by
      ext q; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, meanZeroUnitSet]
      constructor
      · rintro ⟨c, ⟨_, hu⟩, rfl⟩; rw [hquad_eq, hu]
      · rintro rfl; obtain ⟨_, c₀, ⟨ho, hu⟩, rfl⟩ := sigma2Sq_set_nonempty h2 hνd_pos ν r
        exact ⟨c₀, ⟨ho, hu⟩, by rw [hquad_eq, hu]⟩
    unfold sigma2Sq; rw [hset, csSup_singleton]
  have hdel : doeblinFloor ν r = 0 := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun p _ => div_nonneg (hr_nn p.1 p.2) (hν p.2).le)
    obtain ⟨a₀⟩ := ‹Nonempty β›
    have hb_ex : ∃ b : β, b ≠ a₀ := by
      by_contra h; push Not at h
      have : (Finset.univ : Finset β) ⊆ {a₀} := fun b _ => Finset.mem_singleton.mpr (h b)
      have := Finset.card_le_card this; simp at this; omega
    obtain ⟨b₀, hb₀⟩ := hb_ex
    have hy_ex : ∃ y : α, r a₀ y ≠ 0 := by
      by_contra h; push Not at h; have := hr_row a₀; simp [h] at this
    obtain ⟨y₀, hy₀⟩ := hy_ex
    exact (Finset.inf'_le (f := fun p : β × α => densityRatio ν r p.1 p.2) (Finset.mem_univ (b₀, y₀))).trans_eq
      (by simp [densityRatio, (hdisj a₀ b₀ y₀ hb₀.symm).resolve_left hy₀])
  exact ⟨hG, by unfold gramTrace; simp [hG], hsig, hdel⟩
end DisjointContrast

end CollatzAnalytic.KrasikovMultiStepForwardKernelDoeblinBase

/- APAF Bioinformatics | KrasikovMultiStepForwardKernelDoeblinBase.lean | Approved | 2026-12-27 -/
