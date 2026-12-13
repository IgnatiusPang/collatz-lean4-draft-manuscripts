/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import PostTaoBridge.ThreeAdicEntropyCalculusBase

/-!
# Track A6 (Module 1B-ii): Finite Conditional Entropy & Product Identities

Reusable finite-type probability & Shannon conditional entropy toolkit:
`pushLaw`, `condEnt`, chain rule (`condEnt_chain_rule`), data-processing
(`condEnt_data_processing_cond`), fibre conditioning (`condEnt_fiber_pair`),
i.i.d. product entropy (`finEntropy_prod_const_pi`), and `binEntropy_le_two_sqrt`.
-/

namespace PostTaoBridge.FiniteCondEntropyCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.ThreeAdicEntropyCalculusBase

noncomputable section

/-- Pushforward of a finite measure along `f : α → β`. -/
def pushLaw {α β : Type*} [Fintype α] [Fintype β] (μ : α → ℝ) (f : α → β) (b : β) : ℝ :=
  ∑ a : α, if f a = b then μ a else 0

/-- Finite conditional entropy `H(X | Y) = H(X, Y) - H(Y)`. -/
def condEnt {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : α → ℝ) (X : α → β) (Y : α → γ) : ℝ :=
  finEntropy (pushLaw μ fun a => (X a, Y a)) - finEntropy (pushLaw μ Y)

theorem pushLaw_nonneg {α β : Type*} [Fintype α] [Fintype β]
    (μ : α → ℝ) (hnn : ∀ a, 0 ≤ μ a) (f : α → β) (b : β) : 0 ≤ pushLaw μ f b :=
  Finset.sum_nonneg fun a _ => by split_ifs <;> [exact hnn a; exact le_rfl]

theorem pushLaw_sum {α β : Type*} [Fintype α] [Fintype β]
    (μ : α → ℝ) (hsum : ∑ a, μ a = 1) (f : α → β) : ∑ b, pushLaw μ f b = 1 := by
  unfold pushLaw; rw [Finset.sum_comm]
  calc ∑ a : α, ∑ b : β, (if f a = b then μ a else 0)
      = ∑ a : α, μ a := Finset.sum_congr rfl fun a _ => by simp [eq_comm]
    _ = 1 := hsum

theorem pushLaw_comp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : α → ℝ) (f : α → β) (g : β → γ) :
    pushLaw (pushLaw μ f) g = pushLaw μ (fun a => g (f a)) := by
  ext c; unfold pushLaw
  have h1 : ∀ b : β, (if g b = c then ∑ a : α, if f a = b then μ a else 0 else 0) =
      ∑ a : α, if f a = b ∧ g b = c then μ a else 0 := fun b => by
    by_cases hb : g b = c <;> simp [hb]
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h2 : ∀ b : β, (if f a = b ∧ g b = c then μ a else 0) =
      if b = f a then (if g (f a) = c then μ a else 0) else 0 := fun b => by
    by_cases hb : b = f a
    · subst hb; simp
    · have hne : f a ≠ b := fun h => hb h.symm
      simp [hb, hne]
  simp_rw [h2]; rw [Finset.sum_ite_eq' Finset.univ (f a)]; simp

theorem pushLaw_equiv {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : α → ℝ) (X : α → β) (e : β ≃ γ) :
    finEntropy (pushLaw μ (fun a => e (X a))) = finEntropy (pushLaw μ X) := by
  rw [← pushLaw_comp μ X e]
  have hpt : (fun b : β => pushLaw (pushLaw μ X) e (e b)) = pushLaw μ X := by
    ext b
    change (∑ b' : β, if e b' = e b then pushLaw μ X b' else 0) = pushLaw μ X b
    refine (Finset.sum_eq_single b (fun b' _ hb => ?_)
      (fun h => absurd (Finset.mem_univ _) h)).trans (by simp)
    split_ifs with h
    · exact absurd (e.injective h) hb
    · rfl
  rw [← finEntropy_comp_equiv e (pushLaw (pushLaw μ X) e), hpt]

theorem finEntropy_pushLaw_inj {α β : Type*} [Fintype α] [Fintype β]
    (μ : α → ℝ) (f : α → β) (hf : Function.Injective f) :
    finEntropy (pushLaw μ f) = finEntropy μ := by
  have hpt : ∀ a : α, pushLaw μ f (f a) = μ a := fun a => by
    unfold pushLaw
    have h1 : ∀ x : α, (if f x = f a then μ x else 0) = if x = a then μ x else 0 := fun x => by
      by_cases hxa : x = a <;> simp [hxa, hf.ne]
    simp_rw [h1]; simp
  have h0 : ∀ b : β, b ∉ Finset.image f Finset.univ → pushLaw μ f b = 0 := fun b hb => by
    unfold pushLaw; refine Finset.sum_eq_zero fun a _ => ?_
    have hne : f a ≠ b := fun h => hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, h⟩)
    simp [hne]
  unfold finEntropy; congr 1
  have hsum : ∑ b : β, (if pushLaw μ f b = 0 then (0 : ℝ) else pushLaw μ f b * Real.log (pushLaw μ f b)) =
      ∑ b ∈ Finset.image f Finset.univ,
        if pushLaw μ f b = 0 then (0 : ℝ) else pushLaw μ f b * Real.log (pushLaw μ f b) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
    rw [h0 b hb]; simp
  rw [hsum, Finset.sum_image (fun a _ a' _ h => hf h)]
  refine Finset.sum_congr rfl fun a _ => by rw [hpt a]

theorem finEntropy_pushLaw_comp_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : α → ℝ) (hnn : ∀ a, 0 ≤ μ a) (X : α → β) (f : β → γ) :
    finEntropy (pushLaw μ (fun a => f (X a))) ≤ finEntropy (pushLaw μ X) := by
  let q := pushLaw μ X
  let p := pushLaw μ (fun a => f (X a))
  have hq_nn : ∀ b, 0 ≤ q b := pushLaw_nonneg μ hnn X
  have hp_eq : ∀ b : β, q b ≤ p (f b) := fun b => by
    have hcomp : p (f b) = pushLaw q f (f b) := (congrFun (pushLaw_comp μ X f) (f b)).symm
    rw [hcomp]
    change q b ≤ ∑ x : β, if f x = f b then q x else 0
    calc q b = if f b = f b then q b else 0 := by simp
      _ ≤ ∑ x : β, if f x = f b then q x else 0 :=
        Finset.single_le_sum (f := fun x : β => if f x = f b then q x else 0)
          (fun x _ => by split_ifs <;> [exact hq_nn x; exact le_rfl]) (Finset.mem_univ b)
  have hpt : ∀ b : β, (if q b = 0 then (0 : ℝ) else q b * Real.log (q b)) ≤
      if q b = 0 then (0 : ℝ) else q b * Real.log (p (f b)) := fun b => by
    by_cases hq0 : q b = 0
    · simp [hq0]
    · have hq_pos : 0 < q b := lt_of_le_of_ne (hq_nn b) (Ne.symm hq0)
      have hp_pos : 0 < p (f b) := lt_of_lt_of_le hq_pos (hp_eq b)
      simp only [hq0, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hq_pos (hp_eq b)) hq_pos.le
  have hlhs : ∑ b : β, (if q b = 0 then (0 : ℝ) else q b * Real.log (p (f b))) = -finEntropy p := by
    have hp_unfold : ∀ c : γ, p c = ∑ b : β, if f b = c then q b else 0 := fun c => by
      exact (congrFun (pushLaw_comp μ X f) c).symm
    have hgroup : ∑ b : β, (if q b = 0 then (0 : ℝ) else q b * Real.log (p (f b))) =
        ∑ c : γ, ∑ b : β, if f b = c then
          (if q b = 0 then (0 : ℝ) else q b * Real.log (p c)) else 0 := by
      have h1 : ∀ b : β, (if q b = 0 then (0 : ℝ) else q b * Real.log (p (f b))) =
          ∑ c : γ, if f b = c then (if q b = 0 then (0 : ℝ) else q b * Real.log (p c)) else 0 :=
        fun b => by
          have h2 : ∀ c : γ, (if f b = c then (if q b = 0 then (0 : ℝ) else q b * Real.log (p c)) else 0) =
              if c = f b then (if q b = 0 then (0 : ℝ) else q b * Real.log (p (f b))) else 0 :=
            fun c => by
              by_cases hbc : c = f b
              · subst hbc; simp
              · simp [hbc, Ne.symm hbc]
          simp_rw [h2]; simp
      simp_rw [h1]; exact Finset.sum_comm
    rw [hgroup]; unfold finEntropy; rw [neg_neg]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hpc0 : p c = 0
    · simp only [hpc0, ↓reduceIte]; refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hfb : f b = c
      · have hqb0 : q b = 0 := by
          have := hp_eq b; rw [hfb, hpc0] at this; linarith [hq_nn b]
        simp [hfb, hqb0]
      · simp [hfb]
    · simp only [hpc0, ↓reduceIte]
      have hsum_c : ∑ b : β, (if f b = c then (if q b = 0 then (0 : ℝ) else q b * Real.log (p c)) else 0) =
          (∑ b : β, if f b = c then q b else 0) * Real.log (p c) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hfb : f b = c
        · by_cases hqb : q b = 0 <;> simp [hfb, hqb]
        · simp [hfb]
      rw [hsum_c, ← hp_unfold c]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset β)) fun b _ => hpt b
  rw [hlhs] at hsum
  have hq_lhs : ∑ b : β, (if q b = 0 then (0 : ℝ) else q b * Real.log (q b)) = -finEntropy q := by
    unfold finEntropy; ring
  rw [hq_lhs] at hsum; linarith

theorem finEntropy_pushLaw_pair_le_add {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : α → ℝ) (hnn : ∀ a, 0 ≤ μ a) (hsum : ∑ a, μ a = 1) (Y : α → β) (Z : α → γ) :
    finEntropy (pushLaw μ fun a => (Y a, Z a)) ≤
      finEntropy (pushLaw μ Y) + finEntropy (pushLaw μ Z) := by
  let p := pushLaw μ (fun a => (Y a, Z a))
  let pY := pushLaw μ Y
  let pZ := pushLaw μ Z
  have hp_nn : ∀ yz, 0 ≤ p yz := pushLaw_nonneg μ hnn _
  have hpY_nn : ∀ y, 0 ≤ pY y := pushLaw_nonneg μ hnn Y
  have hpZ_nn : ∀ z, 0 ≤ pZ z := pushLaw_nonneg μ hnn Z
  have hp_sum : ∑ yz : β × γ, p yz = 1 := pushLaw_sum μ hsum _
  have hpY_sum : ∑ y : β, pY y = 1 := pushLaw_sum μ hsum Y
  have hpZ_sum : ∑ z : γ, pZ z = 1 := pushLaw_sum μ hsum Z
  have hmargY : ∀ y : β, ∑ z : γ, p (y, z) = pY y := fun y => by
    dsimp [p, pY]; unfold pushLaw; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hy : Y a = y
    · refine (Finset.sum_eq_single (Z a) (fun z _ hz => ?_)
          (fun h => absurd (Finset.mem_univ _) h)).trans ?_
      · dsimp only; split_ifs with h
        · exact absurd (Prod.ext_iff.mp h).2.symm hz
        · rfl
      · dsimp only; split_ifs <;> simp_all
    · refine (Finset.sum_eq_zero fun z _ => ?_).trans (by simp [hy])
      dsimp only; split_ifs with h
      · exact absurd (Prod.ext_iff.mp h).1 hy
      · rfl
  have hmargZ : ∀ z : γ, ∑ y : β, p (y, z) = pZ z := fun z => by
    dsimp [p, pZ]; unfold pushLaw; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hz : Z a = z
    · refine (Finset.sum_eq_single (Y a) (fun y _ hy => ?_)
          (fun h => absurd (Finset.mem_univ _) h)).trans ?_
      · dsimp only; split_ifs with h
        · exact absurd (Prod.ext_iff.mp h).1.symm hy
        · rfl
      · dsimp only; split_ifs <;> simp_all
    · refine (Finset.sum_eq_zero fun y _ => ?_).trans (by simp [hz])
      dsimp only; split_ifs with h
      · exact absurd (Prod.ext_iff.mp h).2 hz
      · rfl
  have hgibbs : ∀ yz : β × γ, p yz - pY yz.1 * pZ yz.2 ≤
      if p yz = 0 then (0 : ℝ) else p yz * Real.log (p yz / (pY yz.1 * pZ yz.2)) := by
    intro ⟨y, z⟩
    by_cases hp0 : p (y, z) = 0
    · simp only [hp0, ↓reduceIte, zero_sub]; linarith [mul_nonneg (hpY_nn y) (hpZ_nn z)]
    · have hpp : 0 < p (y, z) := lt_of_le_of_ne (hp_nn (y, z)) (Ne.symm hp0)
      have hy_pos : 0 < pY y := lt_of_lt_of_le hpp
        (hmargY y ▸ Finset.single_le_sum (fun z' _ => hp_nn (y, z')) (Finset.mem_univ z))
      have hz_pos : 0 < pZ z := lt_of_lt_of_le hpp
        (hmargZ z ▸ Finset.single_le_sum (fun y' _ => hp_nn (y', z)) (Finset.mem_univ y))
      simp only [hp0, ↓reduceIte]
      have hlog := Real.log_le_sub_one_of_pos (show 0 < (pY y * pZ z) / p (y, z) by positivity)
      rw [Real.log_div (by positivity) hpp.ne'] at hlog
      rw [Real.log_div hpp.ne' (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hlog hpp.le
      have hrhs : p (y, z) * ((pY y * pZ z) / p (y, z) - 1) = pY y * pZ z - p (y, z) := by
        field_simp [hpp.ne']
      linarith
  have hsum_g := Finset.sum_le_sum (s := (Finset.univ : Finset (β × γ))) fun yz _ => hgibbs yz
  have hlhs0 : ∑ yz : β × γ, (p yz - pY yz.1 * pZ yz.2) = 0 := by
    rw [Finset.sum_sub_distrib, hp_sum, Fintype.sum_prod_type]
    have hp2 : ∑ y : β, ∑ z : γ, pY y * pZ z = 1 := by
      simp_rw [← Finset.mul_sum, hpZ_sum, mul_one, hpY_sum]
    linarith
  have hrhs_eq : ∑ yz : β × γ, (if p yz = 0 then (0 : ℝ) else
      p yz * Real.log (p yz / (pY yz.1 * pZ yz.2))) =
      -finEntropy p + finEntropy pY + finEntropy pZ := by
    have hterm : ∀ yz : β × γ,
        (if p yz = 0 then (0 : ℝ) else p yz * Real.log (p yz / (pY yz.1 * pZ yz.2))) =
        (if p yz = 0 then 0 else p yz * Real.log (p yz)) -
          p yz * Real.log (pY yz.1) - p yz * Real.log (pZ yz.2) := by
      intro ⟨y, z⟩
      by_cases hp0 : p (y, z) = 0
      · simp [hp0]
      · have hpp : 0 < p (y, z) := lt_of_le_of_ne (hp_nn (y, z)) (Ne.symm hp0)
        have hy_pos : 0 < pY y := lt_of_lt_of_le hpp
          (hmargY y ▸ Finset.single_le_sum (fun z' _ => hp_nn (y, z')) (Finset.mem_univ z))
        have hz_pos : 0 < pZ z := lt_of_lt_of_le hpp
          (hmargZ z ▸ Finset.single_le_sum (fun y' _ => hp_nn (y', z)) (Finset.mem_univ y))
        simp only [hp0, ↓reduceIte]
        rw [Real.log_div hpp.ne' (mul_ne_zero hy_pos.ne' hz_pos.ne'), Real.log_mul hy_pos.ne' hz_pos.ne']
        ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hs1 : ∑ yz : β × γ, p yz * Real.log (pY yz.1) = -finEntropy pY := by
      rw [Fintype.sum_prod_type]; unfold finEntropy; rw [neg_neg]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only; rw [← Finset.sum_mul, hmargY y]; by_cases hy0 : pY y = 0 <;> simp [hy0]
    have hs2 : ∑ yz : β × γ, p yz * Real.log (pZ yz.2) = -finEntropy pZ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]; unfold finEntropy; rw [neg_neg]
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only; rw [← Finset.sum_mul, hmargZ z]; by_cases hz0 : pZ z = 0 <;> simp [hz0]
    unfold finEntropy at *; linarith
  linarith

theorem condEnt_le_add_condEnt_pair {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (μ : α → ℝ) (hnn : ∀ a, 0 ≤ μ a) (hsum : ∑ a, μ a = 1)
    (X : α → β) (Y : α → γ) (Z : α → δ) :
    condEnt μ X Z ≤ finEntropy (pushLaw μ Y) + condEnt μ X (fun a => (Z a, Y a)) := by
  unfold condEnt
  have h1 := finEntropy_pushLaw_comp_le μ hnn (fun a => (X a, (Z a, Y a))) (fun p => (p.1, p.2.1))
  have h2 := finEntropy_pushLaw_pair_le_add μ hnn hsum Z Y
  linarith

theorem condEnt_chain_rule {α β₁ β₂ γ : Type*}
    [Fintype α] [Fintype β₁] [Fintype β₂] [Fintype γ]
    (μ : α → ℝ) (X₁ : α → β₁) (X₂ : α → β₂) (Z : α → γ) :
    condEnt μ (fun a => (X₁ a, X₂ a)) Z =
      condEnt μ X₁ Z + condEnt μ X₂ (fun a => (X₁ a, Z a)) := by
  unfold condEnt
  let e1 : (β₁ × β₂) × γ ≃ β₂ × (β₁ × γ) :=
    { toFun := fun p => (p.1.2, (p.1.1, p.2))
      invFun := fun q => ((q.2.1, q.1), q.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h_eq := pushLaw_equiv μ (fun a => ((X₁ a, X₂ a), Z a)) e1
  have h_fn : (fun a => e1 ((X₁ a, X₂ a), Z a)) = fun a => (X₂ a, (X₁ a, Z a)) := rfl
  rw [h_fn] at h_eq
  linarith

theorem condEnt_eq_neg_div_sum {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : α → ℝ) (hnn : ∀ a, 0 ≤ μ a) (X : α → β) (Z : α → γ) :
    condEnt μ X Z = -∑ xz : β × γ,
      if pushLaw μ (fun a => (X a, Z a)) xz = 0 then (0 : ℝ) else
        pushLaw μ (fun a => (X a, Z a)) xz *
          Real.log (pushLaw μ (fun a => (X a, Z a)) xz / pushLaw μ Z xz.2) := by
  let p := pushLaw μ (fun a => (X a, Z a))
  let pZ := pushLaw μ Z
  have hp_nn : ∀ xz, 0 ≤ p xz := pushLaw_nonneg μ hnn _
  have hmargZ : ∀ z : γ, ∑ x : β, p (x, z) = pZ z := fun z => by
    dsimp [p, pZ]; unfold pushLaw; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hz : Z a = z
    · refine (Finset.sum_eq_single (X a) (fun x _ hx => ?_)
          (fun h => absurd (Finset.mem_univ _) h)).trans ?_
      · dsimp only; split_ifs with h
        · exact absurd (Prod.ext_iff.mp h).1.symm hx
        · rfl
      · dsimp only; split_ifs <;> simp_all
    · refine (Finset.sum_eq_zero fun x _ => ?_).trans (by simp [hz])
      dsimp only; split_ifs with h
      · exact absurd (Prod.ext_iff.mp h).2 hz
      · rfl
  unfold condEnt finEntropy
  have hz_eq : ∑ z : γ, (if pZ z = 0 then (0 : ℝ) else pZ z * Real.log (pZ z)) =
      ∑ xz : β × γ, if p xz = 0 then (0 : ℝ) else p xz * Real.log (pZ xz.2) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz0 : pZ z = 0
    · simp only [hz0, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun x _ => ?_
      have hx0 : p (x, z) = 0 := by
        have := hmargZ z ▸ Finset.single_le_sum (fun x' _ => hp_nn (x', z)) (Finset.mem_univ x)
        linarith [hp_nn (x, z)]
      simp [hx0]
    · simp only [hz0, ↓reduceIte]
      have hsum_x : ∑ x : β, (if p (x, z) = 0 then (0 : ℝ) else p (x, z) * Real.log (pZ z)) =
          (∑ x : β, p (x, z)) * Real.log (pZ z) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx0 : p (x, z) = 0 <;> simp [hx0]
      rw [hsum_x, hmargZ z]
  have hsub : (∑ xz : β × γ, if p xz = 0 then (0 : ℝ) else p xz * Real.log (p xz)) -
      (∑ xz : β × γ, if p xz = 0 then (0 : ℝ) else p xz * Real.log (pZ xz.2)) =
      ∑ xz : β × γ, if p xz = 0 then (0 : ℝ) else p xz * Real.log (p xz / pZ xz.2) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun xz _ => ?_
    by_cases hxz : p xz = 0
    · simp [hxz]
    · have hx_pos : 0 < p xz := lt_of_le_of_ne (hp_nn xz) (Ne.symm hxz)
      have hz_pos : 0 < pZ xz.2 := lt_of_lt_of_le hx_pos
        (hmargZ xz.2 ▸ Finset.single_le_sum (fun x' _ => hp_nn (x', xz.2)) (Finset.mem_univ xz.1))
      simp only [hxz, ↓reduceIte]; rw [Real.log_div hx_pos.ne' hz_pos.ne']; ring
  change -∑ xz, (if p xz = 0 then 0 else p xz * Real.log (p xz)) -
      -∑ z, (if pZ z = 0 then 0 else pZ z * Real.log (pZ z)) = _
  linarith [hz_eq, hsub]

theorem condEnt_data_processing_cond {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (μ : α → ℝ) (hnn : ∀ a, 0 ≤ μ a) (X : α → β) (Z : α → γ) (g : γ → δ) :
    condEnt μ X Z ≤ condEnt μ X (fun a => g (Z a)) := by
  rw [condEnt_eq_neg_div_sum μ hnn X Z, condEnt_eq_neg_div_sum μ hnn X (fun a => g (Z a)),
    neg_le_neg_iff]
  let p := pushLaw μ (fun a => (X a, Z a))
  let pZ := pushLaw μ Z
  let q := pushLaw μ (fun a => (X a, g (Z a)))
  let qD := pushLaw μ (fun a => g (Z a))
  have hfib_p : ∀ x : β, ∀ d : δ, ∑ z : γ, (if g z = d then p (x, z) else 0) = q (x, d) := by
    intro x d; dsimp [p, q]; unfold pushLaw
    trans ∑ z : γ, ∑ a : α, if (X a, Z a) = (x, z) ∧ g z = d then μ a else 0
    · refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs with hz
      · exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp_all
      · exact (Finset.sum_eq_zero fun a _ => by split_ifs <;> simp_all).symm
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hgd : (X a, g (Z a)) = (x, d)
      · refine (Finset.sum_eq_single (Z a) (fun z _ hz => ?_)
            (fun h => absurd (Finset.mem_univ _) h)).trans
            (by split_ifs <;> simp_all [Prod.ext_iff])
        split_ifs with h
        · exact absurd (Prod.ext_iff.mp h.1).2.symm hz
        · rfl
      · refine (Finset.sum_eq_zero fun z _ => ?_).trans (by split_ifs <;> simp_all)
        split_ifs with h
        · exact absurd (show (X a, g (Z a)) = (x, d) from
            Prod.ext (Prod.ext_iff.mp h.1).1 (Eq.trans (congrArg g (Prod.ext_iff.mp h.1).2) h.2)) hgd
        · rfl
  have hfib_Z : ∀ d : δ, ∑ z : γ, (if g z = d then pZ z else 0) = qD d := fun d => by
    change ∑ z : γ, (if g z = d then pushLaw μ Z z else 0) = pushLaw μ (fun a => g (Z a)) d
    rw [← pushLaw_comp μ Z g]; rfl
  let I : δ → Finset γ := fun d => Finset.univ.filter (fun z : γ => g z = d)
  have hfib_pI : ∀ x : β, ∀ d : δ, ∑ z ∈ I d, p (x, z) = q (x, d) := fun x d => by
    rw [← hfib_p x d, Finset.sum_filter]
  have hfib_ZI : ∀ d : δ, ∑ z ∈ I d, pZ z = qD d := fun d => by
    rw [← hfib_Z d, Finset.sum_filter]
  have hsplit_rhs : ∑ xz : β × γ, (if p xz = 0 then (0 : ℝ) else p xz * Real.log (p xz / pZ xz.2)) =
      ∑ xd : β × δ, ∑ z ∈ I xd.2,
        if p (xd.1, z) = 0 then (0 : ℝ) else p (xd.1, z) * Real.log (p (xd.1, z) / pZ z) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    symm
    calc ∑ d : δ, ∑ z ∈ I d, (if p (x, z) = 0 then (0 : ℝ) else p (x, z) * Real.log (p (x, z) / pZ z))
        = ∑ z ∈ (Finset.univ : Finset δ).biUnion I,
            if p (x, z) = 0 then (0 : ℝ) else p (x, z) * Real.log (p (x, z) / pZ z) := by
          symm; refine Finset.sum_biUnion fun d₁ _ d₂ _ hne => Finset.disjoint_left.mpr fun z h1 h2 => ?_
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (h1.symm.trans h2)
      _ = ∑ z : γ, if p (x, z) = 0 then (0 : ℝ) else p (x, z) * Real.log (p (x, z) / pZ z) := by
          congr 1; ext z; simp [I]
  rw [hsplit_rhs]; refine Finset.sum_le_sum fun xd _ => ?_
  change (if q xd = 0 then (0 : ℝ) else q xd * Real.log (q xd / qD xd.2)) ≤ _
  rw [← Prod.mk.eta (p := xd)]
  dsimp only
  rw [← hfib_pI xd.1 xd.2, ← hfib_ZI xd.2]
  refine log_sum_ineq_finset (I xd.2) (fun z => p (xd.1, z)) pZ
    (fun z _ => pushLaw_nonneg μ hnn _ _) (fun z _ => pushLaw_nonneg μ hnn _ _) ?_
  intro z _ hz0
  have hle : p (xd.1, z) ≤ pZ z := by
    dsimp [p, pZ]; unfold pushLaw
    exact Finset.sum_le_sum fun a _ => by
      by_cases h1 : (X a, Z a) = (xd.1, z)
      · have h2 : Z a = z := congrArg Prod.snd h1
        simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte, le_rfl]
      · simp only [h1, ↓reduceIte]
        split_ifs <;> [exact hnn a; exact le_rfl]
  linarith [pushLaw_nonneg μ hnn (fun a => (X a, Z a)) (xd.1, z)]

theorem condEnt_fiber_pair {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (μ : α → ℝ) (hnn : ∀ a, 0 ≤ μ a) (X : α → β) (Y : α → γ) (Z : α → δ) :
    condEnt μ X (fun a => (Y a, Z a)) =
      ∑ d : δ, if pushLaw μ Z d = 0 then (0 : ℝ) else
        pushLaw μ Z d * condEnt
          (fun xy : β × γ => pushLaw μ (fun a => ((X a, Y a), Z a)) (xy, d) / pushLaw μ Z d)
          Prod.fst Prod.snd := by
  let p := pushLaw μ (fun a => (X a, (Y a, Z a)))
  let pYZ := pushLaw μ (fun a => (Y a, Z a))
  let pZ := pushLaw μ Z
  rw [condEnt_eq_neg_div_sum μ hnn X (fun a => (Y a, Z a))]
  have hsum_d : ∀ d : δ, pushLaw μ Z d ≠ 0 →
      let qd : β × γ → ℝ := fun xy => pushLaw μ (fun a => ((X a, Y a), Z a)) (xy, d) / pZ d
      pZ d * condEnt qd Prod.fst Prod.snd =
        -∑ xy : β × γ, if p (xy.1, (xy.2, d)) = 0 then (0 : ℝ) else
          p (xy.1, (xy.2, d)) * Real.log (p (xy.1, (xy.2, d)) / pYZ (xy.2, d)) := by
    intro d hd qd
    have hqd_nn : ∀ xy, 0 ≤ qd xy := fun xy =>
      div_nonneg (pushLaw_nonneg μ hnn _ _) (pushLaw_nonneg μ hnn _ _)
    rw [condEnt_eq_neg_div_sum qd hqd_nn Prod.fst Prod.snd, mul_neg, Finset.mul_sum]; congr 1
    have hfst : pushLaw qd (fun xy : β × γ => (xy.1, xy.2)) = qd := by ext xy; unfold pushLaw; simp
    have hsnd : ∀ y : γ, pushLaw qd Prod.snd y = pYZ (y, d) / pZ d := fun y => by
      change (∑ x : β × γ, if x.2 = y then qd x else 0) = pYZ (y, d) / pZ d
      have hdiv : (∑ x : β × γ, if x.2 = y then qd x else 0) =
          (∑ x : β × γ, if x.2 = y then
            pushLaw μ (fun a => ((X a, Y a), Z a)) (x, d) else 0) / pZ d := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => ?_
        dsimp [qd]; by_cases hx : x.2 = y <;> simp [hx]
      rw [hdiv]; dsimp [pYZ]; unfold pushLaw; congr 1
      rw [Fintype.sum_prod_type]
      refine (Finset.sum_congr rfl fun x _ => Finset.sum_eq_single y (fun y' _ hy' => ?_)
        (fun h => absurd (Finset.mem_univ _) h)).trans ?_
      · split_ifs with h
        · exact absurd h hy'
        · rfl
      · simp only [↓reduceIte]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hy : (Y a, Z a) = (y, d)
        · refine (Finset.sum_eq_single (X a) (fun x _ hx => ?_)
              (fun h => absurd (Finset.mem_univ _) h)).trans
              (by split_ifs <;> simp_all [Prod.ext_iff])
          split_ifs with h
          · exact absurd (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).1.symm hx
          · rfl
        · refine (Finset.sum_eq_zero fun x _ => ?_).trans (by split_ifs <;> simp_all)
          split_ifs with h
          · exact absurd (show (Y a, Z a) = (y, d) from
              Prod.ext (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).2 (Prod.ext_iff.mp h).2) hy
          · rfl
    refine Finset.sum_congr rfl fun xy _ => ?_
    have hpx : pushLaw qd (fun xy : β × γ => (xy.1, xy.2)) xy = qd xy := congrFun hfst xy
    have hqd_eq : qd xy = p (xy.1, (xy.2, d)) / pZ d := by
      dsimp [qd, p]; unfold pushLaw; congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      simp [Prod.ext_iff, and_assoc]
    rw [hpx, hsnd xy.2, hqd_eq]
    by_cases hp0 : p (xy.1, (xy.2, d)) = 0
    · simp [hp0]
    · have hne0 : p (xy.1, (xy.2, d)) / pZ d ≠ 0 := div_ne_zero hp0 hd
      simp only [hp0, hne0, ↓reduceIte]; rw [div_div_div_cancel_right₀ hd, ← mul_assoc, mul_div_cancel₀ _ hd]
  have hcomb : ∑ d : δ, (if pZ d = 0 then (0 : ℝ) else pZ d * condEnt
        (fun xy : β × γ => pushLaw μ (fun a => ((X a, Y a), Z a)) (xy, d) / pZ d)
        Prod.fst Prod.snd) =
      -∑ d : δ, ∑ xy : β × γ, if p (xy.1, (xy.2, d)) = 0 then (0 : ℝ) else
        p (xy.1, (xy.2, d)) * Real.log (p (xy.1, (xy.2, d)) / pYZ (xy.2, d)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd0 : pZ d = 0
    · simp only [hd0, ↓reduceIte]; symm; rw [neg_eq_zero]; refine Finset.sum_eq_zero fun xy _ => ?_
      have hp0 : p (xy.1, (xy.2, d)) = 0 := by
        have hle : p (xy.1, (xy.2, d)) ≤ pZ d := by
          dsimp [p, pZ]; unfold pushLaw
          exact Finset.sum_le_sum fun a _ => by
            by_cases ha : (X a, (Y a, Z a)) = (xy.1, (xy.2, d))
            · have hz : Z a = d := congrArg (fun q => q.2.2) ha
              simp only [ha, ↓reduceIte]; simp only [hz, ↓reduceIte, le_rfl]
            · simp only [ha, ↓reduceIte]
              split_ifs <;> [exact hnn a; exact le_rfl]
        linarith [pushLaw_nonneg μ hnn (fun a => (X a, (Y a, Z a))) (xy.1, (xy.2, d))]
      simp [hp0]
    · simp only [hd0, ↓reduceIte]; rw [hsum_d d hd0]
  rw [hcomb, neg_inj]
  have hrew : ∑ x : β × (γ × δ),
      (if p x = 0 then (0 : ℝ) else p x * Real.log (p x / pYZ x.2)) =
      ∑ d : δ, ∑ xy : β × γ,
        if p (xy.1, (xy.2, d)) = 0 then (0 : ℝ) else
          p (xy.1, (xy.2, d)) * Real.log (p (xy.1, (xy.2, d)) / pYZ (xy.2, d)) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    calc (∑ x : β, ∑ y : γ, ∑ d : δ,
            if p (x, (y, d)) = 0 then (0 : ℝ) else p (x, (y, d)) * Real.log (p (x, (y, d)) / pYZ (y, d)))
        = ∑ x : β, ∑ d : δ, ∑ y : γ,
            if p (x, (y, d)) = 0 then (0 : ℝ) else p (x, (y, d)) * Real.log (p (x, (y, d)) / pYZ (y, d)) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ d : δ, ∑ x : β, ∑ y : γ,
            if p (x, (y, d)) = 0 then (0 : ℝ) else p (x, (y, d)) * Real.log (p (x, (y, d)) / pYZ (y, d)) :=
          Finset.sum_comm
  dsimp [p, pYZ] at hrew ⊢; rw [← hrew]

private lemma finEntropy_prod2 {β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂]
    (q₁ : β₁ → ℝ) (q₂ : β₂ → ℝ) (_h1n : ∀ b, 0 ≤ q₁ b) (h1s : ∑ b, q₁ b = 1)
    (_h2n : ∀ b, 0 ≤ q₂ b) (h2s : ∑ b, q₂ b = 1) :
    finEntropy (fun x : β₁ × β₂ => q₁ x.1 * q₂ x.2) = finEntropy q₁ + finEntropy q₂ := by
  unfold finEntropy
  have ht : ∀ x : β₁ × β₂,
      (if q₁ x.1 * q₂ x.2 = 0 then (0 : ℝ) else (q₁ x.1 * q₂ x.2) * Real.log (q₁ x.1 * q₂ x.2)) =
      (if q₁ x.1 = 0 then 0 else q₁ x.1 * Real.log (q₁ x.1)) * q₂ x.2 +
        q₁ x.1 * (if q₂ x.2 = 0 then 0 else q₂ x.2 * Real.log (q₂ x.2)) := fun ⟨a, b⟩ => by
    by_cases ha : q₁ a = 0 <;> by_cases hb : q₂ b = 0 <;> simp [ha, hb]
    rw [Real.log_mul ha hb]; ring
  simp_rw [ht, Finset.sum_add_distrib, Fintype.sum_prod_type]
  have s1 : ∑ a : β₁, ∑ b : β₂, (if q₁ a = 0 then (0 : ℝ) else q₁ a * Real.log (q₁ a)) * q₂ b =
      ∑ a : β₁, if q₁ a = 0 then 0 else q₁ a * Real.log (q₁ a) :=
    Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum, h2s, mul_one]
  have s2 : ∑ a : β₁, ∑ b : β₂, q₁ a * (if q₂ b = 0 then (0 : ℝ) else q₂ b * Real.log (q₂ b)) =
      ∑ b : β₂, if q₂ b = 0 then 0 else q₂ b * Real.log (q₂ b) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, h1s, one_mul]
  rw [s1, s2]; ring

theorem finEntropy_prod_const_pi {α : Type*} [Fintype α] (p : α → ℝ)
    (hnn : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1) (k : ℕ) :
    finEntropy (fun x : Fin k → α => ∏ i : Fin k, p (x i)) = (k : ℝ) * finEntropy p := by
  induction k with
  | zero => unfold finEntropy; simp
  | succ k ih =>
    have heq : (fun x : Fin (k + 1) → α => ∏ i : Fin (k + 1), p (x i)) ∘
        (Fin.consEquiv (fun _ : Fin (k + 1) => α)) =
        fun ab : α × (Fin k → α) => p ab.1 * (∏ i : Fin k, p (ab.2 i)) := by
      ext ⟨a, x⟩; exact Fin.prod_univ_succ (fun i => p ((Fin.cons a x : Fin (k + 1) → α) i))
    have hcomp := finEntropy_comp_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => α))
      (fun x : Fin (k + 1) → α => ∏ i : Fin (k + 1), p (x i))
    change finEntropy ((fun x : Fin (k + 1) → α => ∏ i : Fin (k + 1), p (x i)) ∘
        (Fin.consEquiv (fun _ : Fin (k + 1) => α))) = _ at hcomp
    rw [heq] at hcomp
    have hps_nn : ∀ x : Fin k → α, 0 ≤ ∏ i : Fin k, p (x i) :=
      fun x => Finset.prod_nonneg fun i _ => hnn (x i)
    have hps_sum : ∑ x : Fin k → α, ∏ i : Fin k, p (x i) = 1 := by
      calc ∑ x : Fin k → α, ∏ i : Fin k, p (x i)
          = ∏ _i : Fin k, ∑ a : α, p a := (Fintype.prod_sum (fun _ a => p a)).symm
        _ = 1 := by simp [hsum]
    rw [← hcomp, finEntropy_prod2 p _ hnn hsum hps_nn hps_sum, ih]; push_cast; ring

theorem binEntropy_le_two_sqrt {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    -(if q = 0 then (0 : ℝ) else q * Real.log q) -
      (if 1 - q = 0 then (0 : ℝ) else (1 - q) * Real.log (1 - q)) ≤ 2 * Real.sqrt q := by
  have hsqrt_ge : q ≤ Real.sqrt q := by
    calc q = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt hq0).symm
      _ ≤ 1 * Real.sqrt q := mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hq1) (Real.sqrt_nonneg q)
      _ = Real.sqrt q := one_mul _
  have h1 : -(if q = 0 then (0 : ℝ) else q * Real.log q) ≤ Real.sqrt q := by
    by_cases hq_eq0 : q = 0
    · simp [hq_eq0]
    · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_eq0)
      simp only [hq_eq0, ↓reduceIte]
      set x : ℝ := Real.sqrt q
      have hx_pos : 0 < x := Real.sqrt_pos.mpr hq_pos
      have hx_sq : x * x = q := Real.mul_self_sqrt hq0
      have hexp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hlog : Real.log ((x * Real.exp 1)⁻¹) ≤ (x * Real.exp 1)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_inv, Real.log_mul hx_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog
      have hneg : -Real.log x ≤ (x * Real.exp 1)⁻¹ := by linarith
      have hx_mul := mul_le_mul_of_nonneg_left hneg hx_pos.le
      have hx_inv_e : x * (x * Real.exp 1)⁻¹ = 1 / Real.exp 1 := by
        field_simp [hx_pos.ne', (Real.exp_pos 1).ne']
      have he_le_half : 1 / Real.exp 1 ≤ (1 / 2 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) hexp
      have hq_log : -q * Real.log q = 2 * x * (-x * Real.log x) := by
        rw [← hx_sq, Real.log_mul hx_pos.ne' hx_pos.ne']; ring
      have hx_bd : -x * Real.log x ≤ 1 / 2 := by linarith
      have hx2 := mul_le_mul_of_nonneg_left hx_bd (by positivity : 0 ≤ 2 * x)
      linarith
  have h2 : -(if 1 - q = 0 then (0 : ℝ) else (1 - q) * Real.log (1 - q)) ≤ Real.sqrt q := by
    by_cases h1q : 1 - q = 0
    · simp [h1q, Real.sqrt_nonneg]
    · have h1q_pos : 0 < 1 - q := lt_of_le_of_ne (by linarith) (Ne.symm h1q)
      simp only [h1q, ↓reduceIte]
      have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 - q) by positivity)
      rw [one_div, Real.log_inv] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog h1q_pos.le
      have hid : (1 - q) * ((1 - q)⁻¹ - 1) = q := by field_simp [h1q_pos.ne']; ring
      linarith
  linarith

end
end PostTaoBridge.FiniteCondEntropyCore

/- APAF Bioinformatics | FiniteCondEntropyCore.lean | Approved | 2026-12-13 -/
