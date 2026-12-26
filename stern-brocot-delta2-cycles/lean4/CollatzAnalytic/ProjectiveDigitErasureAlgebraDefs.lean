/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.OrderOfElement

/-!
# Axiomatic Projective Digit-Erasure Algebra (Pure Mathlib, Zero Project Imports)

Abstracts the universal operator-algebraic core shared across backward `p`-adic Kirchhoff
operators, Mahler-Cartier functional operators, and cross-modulus congruence coverings:

On any uniform `m`-to-`1` finite projective tower `(X r, π r)_{r ≥ 0}` with fibre averages
`fibreAvg π m r` and uniform means `towerMean r`, a family `T : ∀ r, (X r → ℝ) → (X r → ℝ)`
satisfying linearity, base rank-`1`, **(DS-1) Top-Digit Blindness**, and **(DS-2) Tower
Intertwining** obeys five universal laws:
1. **Inhomogeneous `(r + 1)`-fold rank-`≤ 1` collapse & right-scalar absorption.**
2. **Split exact sequence & `(r + 2)`-nilpotent zero-mean radical.**
3. **Exact degree-`(r + 1)` polynomial resolvent & Sherman-Morrison macro eigenvalue.**
4. **Universal pointwise Bellman sub-eigenvector no-amplification.**
5. **Cross-space semidirect collapse on `X r × Y` & commutator uniform equilibrium.**
-/

namespace CollatzAnalytic.ProjectiveDigitErasureAlgebraBase

open scoped BigOperators

section ProjectiveTower

variable {X : ℕ → Type*} [∀ r, Fintype (X r)] [∀ r, Nonempty (X r)] [∀ r, DecidableEq (X r)]
variable (π : ∀ r, X (r + 1) → X r) (m : ℕ)

/-- Uniform expectation over level `r` of the projective tower. -/
noncomputable def towerMean (r : ℕ) (f : X r → ℝ) : ℝ :=
  (∑ x : X r, f x) / (Fintype.card (X r) : ℝ)

/-- Fibre-average projection from level `r + 1` down to level `r`. -/
noncomputable def fibreAvg (r : ℕ) (f : X (r + 1) → ℝ) (y : X r) : ℝ :=
  (1 / (m : ℝ)) * ∑ x ∈ Finset.univ.filter (fun z : X (r + 1) => π r z = y), f x

lemma tower_branch_pos (hfib : ∀ (r : ℕ) (y : X r),
    (Finset.univ.filter (fun x : X (r + 1) => π r x = y)).card = m) : 0 < m := by
  obtain ⟨x⟩ := ‹∀ r, Nonempty (X r)› 1
  have hmem : x ∈ Finset.univ.filter (fun z : X 1 => π 0 z = π 0 x) := by simp
  have hpos : 0 < (Finset.univ.filter (fun z : X 1 => π 0 z = π 0 x)).card :=
    Finset.card_pos.mpr ⟨x, hmem⟩
  rw [hfib 0 (π 0 x)] at hpos
  exact hpos

lemma card_tower_succ (hfib : ∀ (r : ℕ) (y : X r),
    (Finset.univ.filter (fun x : X (r + 1) => π r x = y)).card = m) (r : ℕ) :
    Fintype.card (X (r + 1)) = m * Fintype.card (X r) := by
  have h := Finset.card_eq_sum_card_fiberwise (f := π r) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  simp_rw [Finset.card_univ, hfib r, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  linarith

lemma towerMean_const (r : ℕ) (c : ℝ) : towerMean (X := X) r (fun _ => c) = c := by
  unfold towerMean
  have hne : (Fintype.card (X r) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := X r)
  simp [Finset.sum_const, nsmul_eq_mul, hne]

lemma towerMean_add (r : ℕ) (f g : X r → ℝ) :
    towerMean r (fun x => f x + g x) = towerMean r f + towerMean r g := by
  unfold towerMean; rw [Finset.sum_add_distrib, add_div]

lemma towerMean_sub (r : ℕ) (f g : X r → ℝ) :
    towerMean r (fun x => f x - g x) = towerMean r f - towerMean r g := by
  unfold towerMean; rw [Finset.sum_sub_distrib, sub_div]

lemma towerMean_smul (r : ℕ) (c : ℝ) (f : X r → ℝ) :
    towerMean r (fun x => c * f x) = c * towerMean r f := by
  unfold towerMean; rw [← Finset.mul_sum, mul_div_assoc]

lemma towerMean_sum {ι : Type*} (S : Finset ι) (r : ℕ) (F : ι → X r → ℝ) :
    towerMean r (fun x => ∑ a ∈ S, F a x) = ∑ a ∈ S, towerMean r (F a) := by
  unfold towerMean; rw [Finset.sum_comm, Finset.sum_div]

lemma fibreAvg_add (r : ℕ) (f g : X (r + 1) → ℝ) (y : X r) :
    fibreAvg π m r (fun x => f x + g x) y = fibreAvg π m r f y + fibreAvg π m r g y := by
  unfold fibreAvg; rw [Finset.sum_add_distrib, mul_add]

lemma fibreAvg_sub (r : ℕ) (f g : X (r + 1) → ℝ) (y : X r) :
    fibreAvg π m r (fun x => f x - g x) y = fibreAvg π m r f y - fibreAvg π m r g y := by
  unfold fibreAvg; rw [Finset.sum_sub_distrib, mul_sub]

lemma fibreAvg_smul (r : ℕ) (c : ℝ) (f : X (r + 1) → ℝ) (y : X r) :
    fibreAvg π m r (fun x => c * f x) y = c * fibreAvg π m r f y := by
  unfold fibreAvg; rw [← Finset.mul_sum]; ring

lemma fibreAvg_sum {ι : Type*} (S : Finset ι) (r : ℕ) (F : ι → X (r + 1) → ℝ) (y : X r) :
    fibreAvg π m r (fun x => ∑ a ∈ S, F a x) y = ∑ a ∈ S, fibreAvg π m r (F a) y := by
  unfold fibreAvg; rw [Finset.sum_comm, Finset.mul_sum]

lemma fibreAvg_pullback (hfib : ∀ (r : ℕ) (y : X r),
    (Finset.univ.filter (fun x : X (r + 1) => π r x = y)).card = m)
    (r : ℕ) (g : X r → ℝ) (y : X r) :
    fibreAvg π m r (fun x => g (π r x)) y = g y := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (tower_branch_pos π m hfib).ne'
  unfold fibreAvg
  have hsum : ∑ x ∈ Finset.univ.filter (fun z : X (r + 1) => π r z = y), g (π r x) =
      ∑ _x ∈ Finset.univ.filter (fun z : X (r + 1) => π r z = y), g y :=
    Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
  rw [hsum, Finset.sum_const, hfib r y, nsmul_eq_mul]
  field_simp [hm]

lemma towerMean_fibreAvg (hfib : ∀ (r : ℕ) (y : X r),
    (Finset.univ.filter (fun x : X (r + 1) => π r x = y)).card = m)
    (r : ℕ) (f : X (r + 1) → ℝ) :
    towerMean r (fibreAvg π m r f) = towerMean (r + 1) f := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (tower_branch_pos π m hfib).ne'
  have hsum : ∑ y : X r, ∑ x ∈ Finset.univ.filter (fun z : X (r + 1) => π r z = y), f x =
      ∑ x : X (r + 1), f x :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) f
  unfold towerMean fibreAvg
  rw [← Finset.mul_sum, hsum, card_tower_succ π m hfib r]
  push_cast
  have hc : (Fintype.card (X r) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := X r)
  field_simp [hm, hc]

/-! ## 1. Axiomatic Digit-Erasure Algebra `J` -/

/-- A family `T` of linear operators on a uniform `m`-to-`1` projective tower satisfying
base rank-`1`, **(DS-1) Top-Digit Blindness**, and **(DS-2) Tower Intertwining**. -/
structure IsDigitErasureFamily (T : ∀ r, (X r → ℝ) → (X r → ℝ)) : Prop where
  map_add : ∀ r f g x, T r (fun z => f z + g z) x = T r f x + T r g x
  map_smul : ∀ r (c : ℝ) f x, T r (fun z => c * f z) x = c * T r f x
  base_rank_one : ∀ (f : X 0 → ℝ) (x : X 0), T 0 f x = T 0 (fun _ => 1) x * towerMean 0 f
  top_digit_blind : ∀ r (f : X (r + 1) → ℝ) (x : X (r + 1)),
    T (r + 1) f x = T (r + 1) (fun z => fibreAvg π m r f (π r z)) x
  intertwine : ∀ r (f : X (r + 1) → ℝ) (y : X r),
    fibreAvg π m r (T (r + 1) f) y = T r (fibreAvg π m r f) y

/-- Canonical scalar character `Λ(T) = towerMean 0 (T 0 1)`. -/
noncomputable def digitChar (T : ∀ r, (X r → ℝ) → (X r → ℝ)) : ℝ :=
  towerMean 0 (T 0 (fun _ => 1))

lemma IsDigitErasureFamily.map_zero {T : ∀ r, (X r → ℝ) → (X r → ℝ)}
    (hT : IsDigitErasureFamily π m T) (r : ℕ) (x : X r) : T r (fun _ => 0) x = 0 := by
  have h := hT.map_smul r 0 (fun _ => 0) x
  simpa using h

lemma IsDigitErasureFamily.map_sub {T : ∀ r, (X r → ℝ) → (X r → ℝ)}
    (hT : IsDigitErasureFamily π m T) (r : ℕ) (f g : X r → ℝ) (x : X r) :
    T r (fun z => f z - g z) x = T r f x - T r g x := by
  have h := hT.map_add r f (fun z => (-1 : ℝ) * g z) x
  rw [hT.map_smul] at h
  simpa [sub_eq_add_neg] using h

lemma IsDigitErasureFamily.map_sum {T : ∀ r, (X r → ℝ) → (X r → ℝ)}
    (hT : IsDigitErasureFamily π m T) {ι : Type*} (S : Finset ι) (r : ℕ)
    (F : ι → X r → ℝ) (x : X r) :
    T r (fun z => ∑ a ∈ S, F a z) x = ∑ a ∈ S, T r (F a) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hT.map_zero]
  | @insert a U ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [hT.map_add, ih]

lemma towerMean_apply_eq_digitChar_mul (hfib : ∀ (r : ℕ) (y : X r),
    (Finset.univ.filter (fun x : X (r + 1) => π r x = y)).card = m)
    {T : ∀ r, (X r → ℝ) → (X r → ℝ)} (hT : IsDigitErasureFamily π m T) :
    ∀ (r : ℕ) (f : X r → ℝ), towerMean r (T r f) = digitChar T * towerMean r f
  | 0, f => by
      have hfn : T 0 f = fun x => towerMean 0 f * T 0 (fun _ => 1) x := by
        funext x; rw [hT.base_rank_one, mul_comm]
      rw [hfn, towerMean_smul, mul_comm]; rfl
  | r + 1, f => by
      rw [← towerMean_fibreAvg π m hfib r (T (r + 1) f)]
      have hfn : fibreAvg π m r (T (r + 1) f) = T r (fibreAvg π m r f) :=
        funext (hT.intertwine r f)
      rw [hfn, towerMean_apply_eq_digitChar_mul hfib hT r (fibreAvg π m r f),
        towerMean_fibreAvg π m hfib r f]

/-! ## 2. Algebra Operations & Character Homomorphism Laws -/

/-- Canonical rank-`1` uniform expectation family `E r f x = towerMean r f`. -/
noncomputable def unifExpFamily (r : ℕ) (f : X r → ℝ) (_x : X r) : ℝ :=
  towerMean r f

lemma unifExpFamily_isDigitErasure (hfib : ∀ (r : ℕ) (y : X r),
    (Finset.univ.filter (fun x : X (r + 1) => π r x = y)).card = m) :
    IsDigitErasureFamily π m (unifExpFamily (X := X)) where
  map_add := fun r f g _ => towerMean_add r f g
  map_smul := fun r c f _ => towerMean_smul r c f
  base_rank_one := fun f _ => by simp [unifExpFamily, towerMean_const]
  top_digit_blind := fun r f _ => by
    unfold unifExpFamily
    rw [← towerMean_fibreAvg π m hfib r f]
    have hpull : (fun z : X (r + 1) => fibreAvg π m r f (π r z)) =
        fun z => fibreAvg π m r f (π r z) := rfl
    rw [← towerMean_fibreAvg π m hfib r (fun z => fibreAvg π m r f (π r z))]
    congr 1; funext y; exact (fibreAvg_pullback π m hfib r _ y).symm
  intertwine := fun r f y => by
    unfold unifExpFamily
    have hpb := fibreAvg_pullback π m hfib r (fun _ => towerMean (r + 1) f) y
    rw [towerMean_fibreAvg π m hfib r f]
    exact hpb

lemma digitChar_unifExp : digitChar (unifExpFamily (X := X)) = 1 := by
  unfold digitChar unifExpFamily; simp [towerMean_const]

/-- Pointwise sum of two operator families. -/
def addFamily (T S : ∀ r, (X r → ℝ) → (X r → ℝ)) (r : ℕ) (f : X r → ℝ) (x : X r) : ℝ :=
  T r f x + S r f x

/-- Pointwise difference of two operator families. -/
def subFamily (T S : ∀ r, (X r → ℝ) → (X r → ℝ)) (r : ℕ) (f : X r → ℝ) (x : X r) : ℝ :=
  T r f x - S r f x

/-- Scalar multiple of an operator family. -/
def smulFamily (c : ℝ) (T : ∀ r, (X r → ℝ) → (X r → ℝ)) (r : ℕ) (f : X r → ℝ) (x : X r) : ℝ :=
  c * T r f x

/-- Composition of two operator families. -/
def compFamily (T S : ∀ r, (X r → ℝ) → (X r → ℝ)) (r : ℕ) (f : X r → ℝ) (x : X r) : ℝ :=
  T r (S r f) x

/-- Finite sum of operator families. -/
def sumFamily {ι : Type*} (A : Finset ι) (T : ι → ∀ r, (X r → ℝ) → (X r → ℝ))
    (r : ℕ) (f : X r → ℝ) (x : X r) : ℝ :=
  ∑ a ∈ A, T a r f x

lemma IsDigitErasureFamily.add {T S : ∀ r, (X r → ℝ) → (X r → ℝ)}
    (hT : IsDigitErasureFamily π m T) (hS : IsDigitErasureFamily π m S) :
    IsDigitErasureFamily π m (addFamily T S) where
  map_add := fun r f g x => by simp [addFamily, hT.map_add, hS.map_add]; ring
  map_smul := fun r c f x => by simp [addFamily, hT.map_smul, hS.map_smul]; ring
  base_rank_one := fun f x => by
    simp only [addFamily, hT.base_rank_one f x, hS.base_rank_one f x]; ring
  top_digit_blind := fun r f x => by
    simp only [addFamily, hT.top_digit_blind r f x, hS.top_digit_blind r f x]
  intertwine := fun r f y => by
    change fibreAvg π m r (fun x => T (r + 1) f x + S (r + 1) f x) y = _
    rw [fibreAvg_add, hT.intertwine, hS.intertwine]; rfl

lemma IsDigitErasureFamily.smul {T : ∀ r, (X r → ℝ) → (X r → ℝ)}
    (hT : IsDigitErasureFamily π m T) (c : ℝ) :
    IsDigitErasureFamily π m (smulFamily c T) where
  map_add := fun r f g x => by simp [smulFamily, hT.map_add]; ring
  map_smul := fun r d f x => by simp [smulFamily, hT.map_smul]; ring
  base_rank_one := fun f x => by simp [smulFamily, hT.base_rank_one f x]; ring
  top_digit_blind := fun r f x => by simp [smulFamily, hT.top_digit_blind r f x]
  intertwine := fun r f y => by
    change fibreAvg π m r (fun x => c * T (r + 1) f x) y = _
    rw [fibreAvg_smul, hT.intertwine]; rfl

lemma IsDigitErasureFamily.sub {T S : ∀ r, (X r → ℝ) → (X r → ℝ)}
    (hT : IsDigitErasureFamily π m T) (hS : IsDigitErasureFamily π m S) :
    IsDigitErasureFamily π m (subFamily T S) := by
  have heq : subFamily T S = addFamily T (smulFamily (-1) S) := by
    funext r f x; simp [subFamily, addFamily, smulFamily, sub_eq_add_neg]
  rw [heq]; exact hT.add π m (hS.smul π m (-1))

lemma IsDigitErasureFamily.finset_sum {ι : Type*} (A : Finset ι)
    {T : ι → ∀ r, (X r → ℝ) → (X r → ℝ)} (hT : ∀ a ∈ A, IsDigitErasureFamily π m (T a)) :
    IsDigitErasureFamily π m (sumFamily A T) where
  map_add := fun r f g x => by
    simp only [sumFamily]
    have : ∑ a ∈ A, T a r (fun z => f z + g z) x = ∑ a ∈ A, (T a r f x + T a r g x) :=
      Finset.sum_congr rfl fun a ha => (hT a ha).map_add r f g x
    rw [this, Finset.sum_add_distrib]
  map_smul := fun r c f x => by
    simp only [sumFamily, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a ha => (hT a ha).map_smul r c f x
  base_rank_one := fun f x => by
    simp only [sumFamily, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a ha => (hT a ha).base_rank_one f x
  top_digit_blind := fun r f x => by
    simp only [sumFamily]
    exact Finset.sum_congr rfl fun a ha => (hT a ha).top_digit_blind r f x
  intertwine := fun r f y => by
    change fibreAvg π m r (fun x => ∑ a ∈ A, T a (r + 1) f x) y = _
    rw [fibreAvg_sum]
    exact Finset.sum_congr rfl fun a ha => (hT a ha).intertwine r f y

lemma IsDigitErasureFamily.comp {T S : ∀ r, (X r → ℝ) → (X r → ℝ)}
    (hT : IsDigitErasureFamily π m T) (hS : IsDigitErasureFamily π m S) :
    IsDigitErasureFamily π m (compFamily T S) where
  map_add := fun r f g x => by
    simp only [compFamily]
    rw [show S r (fun z => f z + g z) = fun z => S r f z + S r g z from funext (hS.map_add r f g)]
    exact hT.map_add r (S r f) (S r g) x
  map_smul := fun r c f x => by
    simp only [compFamily]
    rw [show S r (fun z => c * f z) = fun z => c * S r f z from funext (hS.map_smul r c f)]
    exact hT.map_smul r c (S r f) x
  base_rank_one := fun f x => by
    simp only [compFamily]
    have hsf : S 0 f = fun z => towerMean 0 f * S 0 (fun _ => 1) z := by
      funext z; rw [hS.base_rank_one f z, mul_comm]
    rw [hsf, hT.map_smul, mul_comm]
  top_digit_blind := fun r f x => by
    simp only [compFamily]
    rw [show S (r + 1) f = S (r + 1) (fun z => fibreAvg π m r f (π r z)) from
      funext (hS.top_digit_blind r f)]
  intertwine := fun r f y => by
    change fibreAvg π m r (T (r + 1) (S (r + 1) f)) y = _
    rw [hT.intertwine, show fibreAvg π m r (S (r + 1) f) = S r (fibreAvg π m r f) from
      funext (hS.intertwine r f)]; rfl

lemma digitChar_add (T S : ∀ r, (X r → ℝ) → (X r → ℝ)) :
    digitChar (addFamily T S) = digitChar T + digitChar S :=
  towerMean_add 0 _ _

lemma digitChar_sub (T S : ∀ r, (X r → ℝ) → (X r → ℝ)) :
    digitChar (subFamily T S) = digitChar T - digitChar S :=
  towerMean_sub 0 _ _

lemma digitChar_smul (c : ℝ) (T : ∀ r, (X r → ℝ) → (X r → ℝ)) :
    digitChar (smulFamily c T) = c * digitChar T :=
  towerMean_smul 0 c _

lemma digitChar_sum {ι : Type*} (A : Finset ι) (T : ι → ∀ r, (X r → ℝ) → (X r → ℝ)) :
    digitChar (sumFamily A T) = ∑ a ∈ A, digitChar (T a) :=
  towerMean_sum A 0 _

lemma digitChar_comp (hfib : ∀ (r : ℕ) (y : X r),
    (Finset.univ.filter (fun x : X (r + 1) => π r x = y)).card = m)
    {T S : ∀ r, (X r → ℝ) → (X r → ℝ)} (hT : IsDigitErasureFamily π m T) :
    digitChar (compFamily T S) = digitChar T * digitChar S :=
  towerMean_apply_eq_digitChar_mul π m hfib hT 0 (S 0 (fun _ => 1))

/-! ## 3. Law 1 & Law 2: Inhomogeneous Collapse, Right Absorption, & Nilpotent Radical -/

/-- Inhomogeneous `k`-fold composition `U_{k-1} ∘ ⋯ ∘ U_0`. -/
def chainComp (U : ℕ → ∀ r, (X r → ℝ) → (X r → ℝ)) : ℕ → ∀ r, (X r → ℝ) → (X r → ℝ)
  | 0, _, f => f
  | k + 1, r, f => U k r (chainComp U k r f)

lemma fibreAvg_chainComp {U : ℕ → ∀ r, (X r → ℝ) → (X r → ℝ)} :
    ∀ {k : ℕ}, (∀ j < k, IsDigitErasureFamily π m (U j)) →
    ∀ (r : ℕ) (f : X (r + 1) → ℝ) (y : X r),
      fibreAvg π m r (chainComp U k (r + 1) f) y = chainComp U k r (fibreAvg π m r f) y
  | 0, _, _, _, _ => rfl
  | k + 1, hU, r, f, y => by
      simp only [chainComp]
      rw [(hU k (Nat.lt_succ_self k)).intertwine]
      congr 1; funext y'
      exact fibreAvg_chainComp (fun j hj => hU j (Nat.lt_trans hj (Nat.lt_succ_self k))) r f y'

/-- **Law 1 (Inhomogeneous `(r + 1)`-Fold Rank-`≤ 1` Collapse):** -/
theorem inhomogeneous_collapse (hfib : ∀ (r : ℕ) (y : X r),
    (Finset.univ.filter (fun x : X (r + 1) => π r x = y)).card = m)
    {U : ℕ → ∀ r, (X r → ℝ) → (X r → ℝ)} :
    ∀ (r : ℕ), (∀ j ≤ r, IsDigitErasureFamily π m (U j)) →
    ∀ (f : X r → ℝ) (x : X r),
      chainComp U (r + 1) r f x = chainComp U (r + 1) r (fun _ => 1) x * towerMean r f
  | 0, hU, f, x => (hU 0 le_rfl).base_rank_one f x
  | r + 1, hU, f, x => by
      have htop : ∀ g : X (r + 1) → ℝ,
          chainComp U (r + 2) (r + 1) g x =
            U (r + 1) (r + 1) (fun z => chainComp U (r + 1) r (fibreAvg π m r g) (π r z)) x :=
        fun g => by
          change U (r + 1) (r + 1) (chainComp U (r + 1) (r + 1) g) x = _
          rw [(hU (r + 1) le_rfl).top_digit_blind]
          congr 1; funext z
          exact fibreAvg_chainComp π m (fun j hj => hU j (by omega)) r g (π r z)
      rw [htop f, htop (fun _ => 1)]
      have h1 : fibreAvg π m r (fun _ : X (r + 1) => (1 : ℝ)) = fun _ => 1 := by
        funext y; exact fibreAvg_pullback π m hfib r (fun _ => 1) y
      rw [h1]
      have hih : (fun z : X (r + 1) => chainComp U (r + 1) r (fibreAvg π m r f) (π r z)) =
          fun z => towerMean (r + 1) f * chainComp U (r + 1) r (fun _ => 1) (π r z) := by
        funext z
        rw [inhomogeneous_collapse hfib r (fun j hj => hU j (by omega)) (fibreAvg π m r f) (π r z),
          towerMean_fibreAvg π m hfib r f, mul_comm]
      rw [hih, (hU (r + 1) le_rfl).map_smul, mul_comm]

/-- **Law 1b (Right-Scalar Absorption):** -/
theorem right_scalar_absorption (hfib : ∀ (r : ℕ) (y : X r),
    (Finset.univ.filter (fun x : X (r + 1) => π r x = y)).card = m)
    {U : ℕ → ∀ r, (X r → ℝ) → (X r → ℝ)} {Y : ∀ r, (X r → ℝ) → (X r → ℝ)}
    (r : ℕ) (hU : ∀ j ≤ r, IsDigitErasureFamily π m (U j))
    (hY : IsDigitErasureFamily π m Y) (f : X r → ℝ) (x : X r) :
    chainComp U (r + 1) r (Y r f) x = digitChar Y * chainComp U (r + 1) r f x := by
  rw [inhomogeneous_collapse π m hfib r hU (Y r f) x,
    inhomogeneous_collapse π m hfib r hU f x,
    towerMean_apply_eq_digitChar_mul π m hfib hY r f]
  ring

/-- **Law 2a (Zero-Mean Ideal Annihilation):** -/
theorem zero_mean_annihilates (hfib : ∀ (r : ℕ) (y : X r),
    (Finset.univ.filter (fun x : X (r + 1) => π r x = y)).card = m)
    {U : ℕ → ∀ r, (X r → ℝ) → (X r → ℝ)} {N : ∀ r, (X r → ℝ) → (X r → ℝ)}
    (r : ℕ) (hU : ∀ j ≤ r, IsDigitErasureFamily π m (U j))
    (hN : IsDigitErasureFamily π m N) (h0 : digitChar N = 0) (f : X r → ℝ) (x : X r) :
    chainComp U (r + 1) r (N r f) x = 0 := by
  rw [right_scalar_absorption π m hfib r hU hN f x, h0, zero_mul]

lemma chainComp_const_eq_iterate (T : ∀ r, (X r → ℝ) → (X r → ℝ)) (r : ℕ) :
    ∀ k f, chainComp (fun _ => T) k r f = (T r)^[k] f
  | 0, _ => rfl
  | k + 1, f => by
      change T r (chainComp (fun _ => T) k r f) = (T r)^[k + 1] f
      rw [chainComp_const_eq_iterate T r k f, Function.iterate_succ_apply']

/-- **Law 2b (`(r + 2)`-Nilpotent Zero-Mean Radical):** -/
theorem zero_mean_radical_nilpotent (hfib : ∀ (r : ℕ) (y : X r),
    (Finset.univ.filter (fun x : X (r + 1) => π r x = y)).card = m)
    {N : ∀ r, (X r → ℝ) → (X r → ℝ)} (hN : IsDigitErasureFamily π m N)
    (h0 : digitChar N = 0) (r : ℕ) (f : X r → ℝ) (x : X r) :
    ((N r)^[r + 2] f) x = 0 := by
  rw [Function.iterate_succ_apply, ← chainComp_const_eq_iterate N r (r + 1)]
  exact zero_mean_annihilates π m hfib r (fun _ _ => hN) hN h0 f x

/-- **Law 2c (Split Exact Decomposition `T = Λ(T) · E + N_T`):** -/
theorem split_exact_decomp (hfib : ∀ (r : ℕ) (y : X r),
    (Finset.univ.filter (fun x : X (r + 1) => π r x = y)).card = m)
    {T : ∀ r, (X r → ℝ) → (X r → ℝ)} (hT : IsDigitErasureFamily π m T) :
    let N := subFamily T (smulFamily (digitChar T) (unifExpFamily (X := X)))
    IsDigitErasureFamily π m N ∧ digitChar N = 0 ∧
      ∀ r f x, T r f x = digitChar T * towerMean r f + N r f x := by
  intro N
  refine ⟨hT.sub π m ((unifExpFamily_isDigitErasure π m hfib).smul π m (digitChar T)), ?_, ?_⟩
  · dsimp only [N]; rw [digitChar_sub, digitChar_smul, digitChar_unifExp]; ring
  · intro r f x; simp [N, subFamily, smulFamily, unifExpFamily]

end ProjectiveTower

end CollatzAnalytic.ProjectiveDigitErasureAlgebraBase

/- APAF Bioinformatics | ProjectiveDigitErasureAlgebraDefs.lean | Approved | 2026-12-26 -/
