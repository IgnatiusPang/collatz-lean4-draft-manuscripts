/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.ProjectiveDigitErasureAlgebraDefs

/-!
# Axiomatic Projective Digit-Erasure Algebra (Facade: Laws 3, 4, & 5)

Re-exports `CollatzAnalytic.ProjectiveDigitErasureAlgebraDefs` (tower definitions,
algebra operations, and Laws 1 & 2) inside the same namespace, and proves Law 3
(degree-`(r + 1)` polynomial resolvent and Sherman-Morrison macro operator), Law 4
(Bellman sub-eigenvector no-amplification), and Law 5 (cross-space semidirect collapse
and commutator equilibrium).
-/

namespace CollatzAnalytic.ProjectiveDigitErasureAlgebraBase

open scoped BigOperators

section ProjectiveTower

variable {X : ℕ → Type*} [∀ r, Fintype (X r)] [∀ r, Nonempty (X r)] [∀ r, DecidableEq (X r)]
variable (π : ∀ r, X (r + 1) → X r) (m : ℕ)

/-! ## 4. Law 3: Exact Degree-`(r + 1)` Polynomial Resolvent & Sherman-Morrison -/

/-- Finite degree-`(r + 1)` polynomial resolvent `(I - P r)⁻¹`. -/
noncomputable def polyResolvent (P : ∀ r, (X r → ℝ) → (X r → ℝ)) (r : ℕ)
    (f : X r → ℝ) (x : X r) : ℝ :=
  (∑ k ∈ Finset.range (r + 1), ((P r)^[k] f) x) +
    (1 - digitChar P)⁻¹ * ((P r)^[r + 1] f) x

lemma iterate_succ_eq_digitChar_mul (hfib : ∀ (r : ℕ) (y : X r),
    (Finset.univ.filter (fun x : X (r + 1) => π r x = y)).card = m)
    {P : ∀ r, (X r → ℝ) → (X r → ℝ)} (hP : IsDigitErasureFamily π m P)
    (r : ℕ) (f : X r → ℝ) (x : X r) :
    ((P r)^[r + 2] f) x = digitChar P * ((P r)^[r + 1] f) x := by
  rw [Function.iterate_succ_apply, ← chainComp_const_eq_iterate P r (r + 1)]
  rw [right_scalar_absorption π m hfib r (fun _ _ => hP) hP f x,
    chainComp_const_eq_iterate P r (r + 1)]

lemma IsDigitErasureFamily.iterate_map_sum {P : ∀ r, (X r → ℝ) → (X r → ℝ)}
    (hP : IsDigitErasureFamily π m P) (r : ℕ) {ι : Type*} (S : Finset ι)
    (F : ι → X r → ℝ) :
    ∀ k x, ((P r)^[k] (fun z => ∑ a ∈ S, F a z)) x = ∑ a ∈ S, ((P r)^[k] (F a)) x
  | 0, _ => rfl
  | k + 1, x => by
      simp_rw [Function.iterate_succ_apply']
      rw [show (P r)^[k] (fun z => ∑ a ∈ S, F a z) = fun z => ∑ a ∈ S, ((P r)^[k] (F a)) z from
        funext (hP.iterate_map_sum r S F k)]
      exact hP.map_sum π m S r (fun a => (P r)^[k] (F a)) x

lemma IsDigitErasureFamily.iterate_map_smul {P : ∀ r, (X r → ℝ) → (X r → ℝ)}
    (hP : IsDigitErasureFamily π m P) (r : ℕ) (c : ℝ) (f : X r → ℝ) :
    ∀ k x, ((P r)^[k] (fun z => c * f z)) x = c * ((P r)^[k] f) x
  | 0, _ => rfl
  | k + 1, x => by
      simp_rw [Function.iterate_succ_apply']
      rw [show (P r)^[k] (fun z => c * f z) = fun z => c * ((P r)^[k] f) z from
        funext (hP.iterate_map_smul r c f k)]
      exact hP.map_smul r c _ x

lemma IsDigitErasureFamily.iterate_map_sub {P : ∀ r, (X r → ℝ) → (X r → ℝ)}
    (hP : IsDigitErasureFamily π m P) (r : ℕ) (f g : X r → ℝ) :
    ∀ k x, ((P r)^[k] (fun z => f z - g z)) x = ((P r)^[k] f) x - ((P r)^[k] g) x
  | 0, _ => rfl
  | k + 1, x => by
      simp_rw [Function.iterate_succ_apply']
      rw [show (P r)^[k] (fun z => f z - g z) = fun z => ((P r)^[k] f) z - ((P r)^[k] g) z from
        funext (hP.iterate_map_sub r f g k)]
      exact hP.map_sub π m r _ _ x

private lemma sum_telescope_sub (f : ℕ → ℝ) :
    ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), f k) - (∑ k ∈ Finset.range (n + 1), f (k + 1)) =
      f 0 - f (n + 1)
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ (fun k => f k) (n + 1),
        Finset.sum_range_succ (fun k => f (k + 1)) (n + 1)]
      have ih := sum_telescope_sub f n
      linarith

/-- **Law 3a (Exact Two-Sided Degree-`(r + 1)` Polynomial Inverse):** -/
theorem polyResolvent_two_sided_inv (hfib : ∀ (r : ℕ) (y : X r),
    (Finset.univ.filter (fun x : X (r + 1) => π r x = y)).card = m)
    {P : ∀ r, (X r → ℝ) → (X r → ℝ)} (hP : IsDigitErasureFamily π m P)
    (hα : digitChar P ≠ 1) (r : ℕ) (f : X r → ℝ) (x : X r) :
    polyResolvent P r f x - P r (polyResolvent P r f) x = f x ∧
      polyResolvent P r (fun z => f z - P r f z) x = f x := by
  have h1α : 1 - digitChar P ≠ 0 := sub_ne_zero.mpr hα.symm
  have hstep := iterate_succ_eq_digitChar_mul π m hfib hP r f x
  have htel := sum_telescope_sub (fun k => ((P r)^[k] f) x) r
  have hleft : polyResolvent P r f x - P r (polyResolvent P r f) x = f x := by
    unfold polyResolvent
    rw [hP.map_add, hP.map_sum π m, hP.map_smul]
    have hiter : ∀ k, P r ((P r)^[k] f) x = ((P r)^[k + 1] f) x :=
      fun k => by rw [← Function.iterate_succ_apply' (P r) k f]
    simp_rw [hiter]
    have hinv : (1 - digitChar P)⁻¹ * (1 - digitChar P) = 1 := inv_mul_cancel₀ h1α
    calc (∑ k ∈ Finset.range (r + 1), ((P r)^[k] f) x) +
            (1 - digitChar P)⁻¹ * ((P r)^[r + 1] f) x -
          ((∑ k ∈ Finset.range (r + 1), ((P r)^[k + 1] f) x) +
            (1 - digitChar P)⁻¹ * ((P r)^[r + 2] f) x)
        = (f x - ((P r)^[r + 1] f) x) +
            (1 - digitChar P)⁻¹ * (((P r)^[r + 1] f) x - ((P r)^[r + 2] f) x) := by
          change _ = _ at htel; rw [Function.iterate_zero_apply] at htel; linarith
      _ = f x - ((P r)^[r + 1] f) x +
            ((1 - digitChar P)⁻¹ * (1 - digitChar P)) * ((P r)^[r + 1] f) x := by
          rw [hstep]; ring
      _ = f x := by rw [hinv]; ring
  have hright : polyResolvent P r (fun z => f z - P r f z) x = f x := by
    unfold polyResolvent
    have hsub_iter : ∀ k, ((P r)^[k] (fun z => f z - P r f z)) x =
        ((P r)^[k] f) x - ((P r)^[k + 1] f) x := fun k => by
      rw [hP.iterate_map_sub π m r f (P r f) k x, Function.iterate_succ_apply]
    simp_rw [hsub_iter, Finset.sum_sub_distrib]
    have hinv : (1 - digitChar P)⁻¹ * (1 - digitChar P) = 1 := inv_mul_cancel₀ h1α
    calc (∑ k ∈ Finset.range (r + 1), ((P r)^[k] f) x) -
            (∑ k ∈ Finset.range (r + 1), ((P r)^[k + 1] f) x) +
            (1 - digitChar P)⁻¹ * (((P r)^[r + 1] f) x - ((P r)^[r + 2] f) x)
        = (f x - ((P r)^[r + 1] f) x) +
            ((1 - digitChar P)⁻¹ * (1 - digitChar P)) * ((P r)^[r + 1] f) x := by
          rw [Function.iterate_zero_apply] at htel; rw [hstep]; linarith
      _ = f x := by rw [hinv]; ring
  exact ⟨hleft, hright⟩

/-- Sherman-Morrison macro operator `M = (I - P)⁻¹ D`. -/
noncomputable def macroOp (P D : ∀ r, (X r → ℝ) → (X r → ℝ)) (r : ℕ)
    (f : X r → ℝ) (x : X r) : ℝ :=
  polyResolvent P r (D r f) x

/-- **Law 3b (Sherman-Morrison Macro Closure & Amplification Identity):** -/
theorem sherman_morrison_macro_eigenval (hfib : ∀ (r : ℕ) (y : X r),
    (Finset.univ.filter (fun x : X (r + 1) => π r x = y)).card = m)
    {P D : ∀ r, (X r → ℝ) → (X r → ℝ)} (hP : IsDigitErasureFamily π m P)
    (hD : IsDigitErasureFamily π m D) (hα : digitChar P ≠ 1) :
    IsDigitErasureFamily π m (macroOp P D) ∧
      digitChar (macroOp P D) = digitChar D / (1 - digitChar P) ∧
      digitChar (macroOp P D) - 1 = (digitChar P + digitChar D - 1) / (1 - digitChar P) := by
  have h1α : 1 - digitChar P ≠ 0 := sub_ne_zero.mpr hα.symm
  have hP_iter_int : ∀ k r (g : X (r + 1) → ℝ) (y : X r),
      fibreAvg π m r ((P (r + 1))^[k] g) y = ((P r)^[k] (fibreAvg π m r g)) y := fun k r g y => by
    have h1 := fibreAvg_chainComp π m (U := fun _ => P) (k := k) (fun _ _ => hP) r g y
    rwa [chainComp_const_eq_iterate, chainComp_const_eq_iterate] at h1
  have hP_iter_add : ∀ r (u v : X r → ℝ) k x,
      ((P r)^[k] (fun z => u z + v z)) x = ((P r)^[k] u) x + ((P r)^[k] v) x :=
    fun r u v k => by
      induction k with
      | zero => intro x; rfl
      | succ k ih =>
          intro x
          simp_rw [Function.iterate_succ_apply']
          rw [show (P r)^[k] (fun z => u z + v z) = fun z => ((P r)^[k] u) z + ((P r)^[k] v) z from
            funext ih]
          exact hP.map_add r _ _ x
  have hM_mem : IsDigitErasureFamily π m (macroOp P D) :=
    { map_add := fun r f g x => by
        unfold macroOp polyResolvent
        rw [show D r (fun z => f z + g z) = fun z => D r f z + D r g z from
          funext (hD.map_add r f g)]
        simp_rw [hP_iter_add r (D r f) (D r g), Finset.sum_add_distrib]
        ring
      map_smul := fun r c f x => by
        unfold macroOp polyResolvent
        rw [show D r (fun z => c * f z) = fun z => c * D r f z from funext (hD.map_smul r c f)]
        simp_rw [hP.iterate_map_smul π m r c (D r f)]
        rw [← Finset.mul_sum]; ring
      base_rank_one := fun f x => by
        unfold macroOp polyResolvent
        rw [show D 0 f = fun z => towerMean 0 f * D 0 (fun _ => 1) z from
          funext fun z => by rw [hD.base_rank_one f z, mul_comm]]
        simp_rw [hP.iterate_map_smul π m 0 (towerMean 0 f) (D 0 (fun _ => 1))]
        rw [← Finset.mul_sum]; ring
      top_digit_blind := fun r f x => by
        unfold macroOp
        rw [show D (r + 1) f = D (r + 1) (fun z => fibreAvg π m r f (π r z)) from
          funext (hD.top_digit_blind r f)]
      intertwine := fun r f y => by
        unfold macroOp polyResolvent
        rw [fibreAvg_add, fibreAvg_sum, fibreAvg_smul]
        simp_rw [hP_iter_int _ r (D (r + 1) f) y,
          show fibreAvg π m r (D (r + 1) f) = D r (fibreAvg π m r f) from
            funext (hD.intertwine r f)]
        rw [Finset.sum_range_succ,
          iterate_succ_eq_digitChar_mul π m hfib hP r (D r (fibreAvg π m r f)) y]
        have hcoef : 1 + (1 - digitChar P)⁻¹ * digitChar P = (1 - digitChar P)⁻¹ := by
          field_simp [h1α]; ring
        calc (∑ k ∈ Finset.range (r + 1), ((P r)^[k] (D r (fibreAvg π m r f))) y) +
                ((P r)^[r + 1] (D r (fibreAvg π m r f))) y +
              (1 - digitChar P)⁻¹ * (digitChar P * ((P r)^[r + 1] (D r (fibreAvg π m r f))) y)
            = (∑ k ∈ Finset.range (r + 1), ((P r)^[k] (D r (fibreAvg π m r f))) y) +
              (1 + (1 - digitChar P)⁻¹ * digitChar P) *
                ((P r)^[r + 1] (D r (fibreAvg π m r f))) y := by ring
          _ = (∑ k ∈ Finset.range (r + 1), ((P r)^[k] (D r (fibreAvg π m r f))) y) +
              (1 - digitChar P)⁻¹ * ((P r)^[r + 1] (D r (fibreAvg π m r f))) y := by rw [hcoef] }
  have hchar : digitChar (macroOp P D) = digitChar D / (1 - digitChar P) := by
    unfold digitChar macroOp polyResolvent
    rw [towerMean_add, towerMean_sum, towerMean_smul]
    rw [show Finset.range (0 + 1) = {0} from rfl, Finset.sum_singleton]
    have h0 : towerMean 0 (fun x => ((P 0)^[0] (D 0 (fun _ => 1))) x) = digitChar D := rfl
    have h1 : towerMean 0 (fun x => ((P 0)^[1] (D 0 (fun _ => 1))) x) =
        digitChar P * digitChar D :=
      towerMean_apply_eq_digitChar_mul π m hfib hP 0 (D 0 (fun _ => 1))
    rw [h0, h1]
    change digitChar D + (1 - digitChar P)⁻¹ * (digitChar P * digitChar D) =
      digitChar D / (1 - digitChar P)
    field_simp [h1α]; ring
  refine ⟨hM_mem, hchar, ?_⟩
  rw [hchar]; field_simp [h1α]; ring

/-! ## 5. Law 4: Universal Pointwise Bellman Sub-Eigenvector No-Amplification -/

/-- **Law 4:** No positive left-inverse resolvent `R = (I - P)⁻¹ ≥ I` can amplify a
sub-unit pointwise Bellman sub-eigenvector `P v + D v ≤ ρ v` (`ρ ≤ 1`) past `ρ`. -/
theorem bellman_sub_eigenvector_no_amplification {Ω : Type*}
    (P D R : (Ω → ℝ) → (Ω → ℝ)) (v : Ω → ℝ) (ρ : ℝ)
    (hR_sub : ∀ f g x, R (fun z => f z - g z) x = R f x - R g x)
    (hR_smul : ∀ (c : ℝ) f x, R (fun z => c * f z) x = c * R f x)
    (hR_nonneg : ∀ f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ R f x)
    (hR_ge_id : ∀ f, (∀ x, 0 ≤ f x) → ∀ x, f x ≤ R f x)
    (hR_left : ∀ f x, R (fun z => f z - P f z) x = f x)
    (hv : ∀ x, 0 ≤ v x) (hρ : ρ ≤ 1)
    (hsub : ∀ x, P v x + D v x ≤ ρ * v x) (x : Ω) :
    R (D v) x ≤ ρ * v x := by
  have hdiff_nn : ∀ z, 0 ≤ (ρ * v z - P v z) - D v z := fun z => by linarith [hsub z]
  have h1 : R (D v) x ≤ R (fun z => ρ * v z - P v z) x := by
    have := hR_nonneg _ hdiff_nn x
    rw [hR_sub] at this; linarith
  have h2 : R (fun z => ρ * v z - P v z) x = v x - (1 - ρ) * R v x := by
    have hsplit : (fun z => ρ * v z - P v z) = fun z => (v z - P v z) - (1 - ρ) * v z := by
      funext z; ring
    rw [hsplit, hR_sub, hR_left, hR_smul]
  have h3 : v x - (1 - ρ) * R v x ≤ ρ * v x := by
    have hge := hR_ge_id v hv x
    have h1ρ : 0 ≤ 1 - ρ := by linarith
    nlinarith
  linarith

/-! ## 6. Law 5: Cross-Space Semidirect Collapse & Commutator Equilibrium -/

section Semidirect

variable {Y : Type*} [Fintype Y] [Nonempty Y] [DecidableEq Y]
variable {ι : Type*} (A : Finset ι)
variable (S : ι → ∀ r, (X r → ℝ) → (X r → ℝ)) (τ : ι → Equiv.Perm Y)

/-- Cross-space semidirect operator on `X r × Y`. -/
def semidirectOp (r : ℕ) (f : X r × Y → ℝ) (xy : X r × Y) : ℝ :=
  ∑ a ∈ A, S a r (fun x' => f (x', τ a xy.2)) xy.1

/-- Marginal projection `Π_Y` averaging out the projective tower coordinate `X r`. -/
noncomputable def marginalProjY (r : ℕ) (f : X r × Y → ℝ) (xy : X r × Y) : ℝ :=
  towerMean r (fun x' => f (x', xy.2))

/-- Reduced Markov operator on `Y` induced by `digitChar`. -/
noncomputable def reducedOpY (g : Y → ℝ) (y : Y) : ℝ :=
  ∑ a ∈ A, digitChar (S a) * g (τ a y)

/-- Collapsed tower operator on `X r` (forgetting `Y`). -/
def sumXOp (r : ℕ) (f : X r → ℝ) (x : X r) : ℝ :=
  ∑ a ∈ A, S a r f x

private lemma semidirectOp_top_digit_blind (hS : ∀ a ∈ A, IsDigitErasureFamily π m (S a))
    (r : ℕ) (f : X (r + 1) × Y → ℝ) (xy : X (r + 1) × Y) :
    semidirectOp A S τ (r + 1) f xy =
      semidirectOp A S τ (r + 1) (fun p => fibreAvg π m r (fun x' => f (x', p.2)) (π r p.1)) xy :=
  Finset.sum_congr rfl fun a ha => (hS a ha).top_digit_blind r (fun x' => f (x', τ a xy.2)) xy.1

private lemma semidirectOp_fibreAvg_intertwine (hS : ∀ a ∈ A, IsDigitErasureFamily π m (S a))
    (r : ℕ) (f : X (r + 1) × Y → ℝ) (x0 : X r) (y : Y) :
    fibreAvg π m r (fun x' => semidirectOp A S τ (r + 1) f (x', y)) x0 =
      semidirectOp A S τ r (fun p => fibreAvg π m r (fun x' => f (x', p.2)) p.1) (x0, y) := by
  unfold semidirectOp
  rw [fibreAvg_sum]
  exact Finset.sum_congr rfl fun a ha => (hS a ha).intertwine r (fun x' => f (x', τ a y)) x0

private lemma semidirectOp_iterate_fibreAvg (hS : ∀ a ∈ A, IsDigitErasureFamily π m (S a)) :
    ∀ k r (f : X (r + 1) × Y → ℝ) (x0 : X r) (y : Y),
      fibreAvg π m r (fun x' => ((semidirectOp A S τ (r + 1))^[k] f) (x', y)) x0 =
        ((semidirectOp A S τ r)^[k]
          (fun p => fibreAvg π m r (fun x' => f (x', p.2)) p.1)) (x0, y)
  | 0, _, _, _, _ => rfl
  | k + 1, r, f, x0, y => by
      simp_rw [Function.iterate_succ_apply']
      rw [semidirectOp_fibreAvg_intertwine π m A S τ hS]
      congr 1; funext p
      exact semidirectOp_iterate_fibreAvg hS k r f p.1 p.2

private lemma semidirectOp_map_smul (hS : ∀ a ∈ A, IsDigitErasureFamily π m (S a))
    (r : ℕ) (c : ℝ) (f : X r × Y → ℝ) (xy : X r × Y) :
    semidirectOp A S τ r (fun p => c * f p) xy = c * semidirectOp A S τ r f xy := by
  unfold semidirectOp; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a ha => (hS a ha).map_smul r c _ _

/-- **Law 5a (Exact `(r + 1)`-Step Marginal `Π_Y` Collapse):** -/
theorem semidirect_iterate_collapse (hfib : ∀ (r : ℕ) (y : X r),
    (Finset.univ.filter (fun x : X (r + 1) => π r x = y)).card = m)
    (hS : ∀ a ∈ A, IsDigitErasureFamily π m (S a)) :
    ∀ (r : ℕ) (f : X r × Y → ℝ) (xy : X r × Y),
      ((semidirectOp A S τ r)^[r + 1] f) xy =
        ((semidirectOp A S τ r)^[r + 1] (marginalProjY r f)) xy
  | 0, f, xy => by
      simp only [Nat.zero_add, Function.iterate_one, semidirectOp, marginalProjY]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [(hS a ha).base_rank_one (fun x' => f (x', τ a xy.2)) xy.1,
        (hS a ha).base_rank_one (fun _ => towerMean 0 (fun x' => f (x', τ a xy.2))) xy.1,
        towerMean_const]
  | r + 1, f, xy => by
      have hstep : ∀ g : X (r + 1) × Y → ℝ,
          ((semidirectOp A S τ (r + 1))^[r + 2] g) xy =
            semidirectOp A S τ (r + 1)
              (fun p => ((semidirectOp A S τ r)^[r + 1]
                (fun q => fibreAvg π m r (fun x' => g (x', q.2)) q.1)) (π r p.1, p.2)) xy :=
        fun g => by
          rw [Function.iterate_succ_apply', semidirectOp_top_digit_blind π m A S τ hS]
          congr 1; funext p
          exact semidirectOp_iterate_fibreAvg π m A S τ hS (r + 1) r g (π r p.1) p.2
      rw [hstep f, hstep (marginalProjY (r + 1) f)]
      have hfg : (fun q : X r × Y => fibreAvg π m r (fun x' => f (x', q.2)) q.1) =
          fun q => fibreAvg π m r (fun x' => f (x', q.2)) q.1 := rfl
      congr 1; funext p
      rw [semidirect_iterate_collapse hfib hS r
        (fun q => fibreAvg π m r (fun x' => f (x', q.2)) q.1) (π r p.1, p.2),
        semidirect_iterate_collapse hfib hS r
          (fun q => fibreAvg π m r (fun x' => marginalProjY (r + 1) f (x', q.2)) q.1)
          (π r p.1, p.2)]
      have hm_eq : marginalProjY r (fun q => fibreAvg π m r (fun x' => f (x', q.2)) q.1) =
          marginalProjY r (fun q =>
            fibreAvg π m r (fun x' => marginalProjY (r + 1) f (x', q.2)) q.1) := by
        funext q
        unfold marginalProjY
        rw [towerMean_fibreAvg π m hfib r (fun x' => f (x', q.2)),
          towerMean_fibreAvg π m hfib r (fun x' => towerMean (r + 1) (fun z => f (z, q.2))),
          towerMean_const]
      rw [hm_eq]

/-- **Law 5b (Exact Marginal Intertwining with `reducedOpY`):** -/
theorem semidirect_intertwine_reduced (hfib : ∀ (r : ℕ) (y : X r),
    (Finset.univ.filter (fun x : X (r + 1) => π r x = y)).card = m)
    (hS : ∀ a ∈ A, IsDigitErasureFamily π m (S a))
    (r : ℕ) (f : X r × Y → ℝ) (y : Y) :
    towerMean r (fun x' => semidirectOp A S τ r f (x', y)) =
      reducedOpY A S τ (fun y' => towerMean r (fun x' => f (x', y'))) y := by
  unfold semidirectOp reducedOpY
  rw [towerMean_sum]
  exact Finset.sum_congr rfl fun a ha =>
    towerMean_apply_eq_digitChar_mul π m hfib (hS a ha) r (fun x' => f (x', τ a y))

/-- **Law 5c (Finite-Set Maximum Principle + Commutator Unique Uniform Equilibrium):** -/
theorem semidirect_commutator_equilibrium (hfib : ∀ (r : ℕ) (y : X r),
    (Finset.univ.filter (fun x : X (r + 1) => π r x = y)).card = m)
    (hS : ∀ a ∈ A, IsDigitErasureFamily π m (S a))
    (hpos : ∀ a ∈ A, 0 < digitChar (S a))
    (hsum1 : ∑ a ∈ A, digitChar (S a) = 1)
    {a₁ a₂ : ι} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (y₀ : Y)
    (htrans : ∀ y : Y, ∃ k : ℕ, (((τ a₁)⁻¹ * τ a₂ * τ a₁ * (τ a₂)⁻¹)^[k]) y₀ = y)
    (r : ℕ) (f : X r × Y → ℝ) (hfix : ∀ xy, semidirectOp A S τ r f xy = f xy) :
    ∀ xy : X r × Y,
      f xy = towerMean r (fun x' => f (x', y₀)) * ((sumXOp A S r)^[r + 1] (fun _ => 1) xy.1) := by
  set g : Y → ℝ := fun y => towerMean r (fun x' => f (x', y))
  have hg_fix : ∀ y : Y, reducedOpY A S τ g y = g y := fun y => by
    rw [← semidirect_intertwine_reduced π m A S τ hfib hS r f y]
    congr 1; funext x'; exact hfix (x', y)
  obtain ⟨y_max, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset Y) g Finset.univ_nonempty
  set M : ℝ := g y_max
  set S_M : Finset Y := Finset.univ.filter (fun y : Y => g y = M)
  have hfwd : ∀ a ∈ A, ∀ y ∈ S_M, τ a y ∈ S_M := fun a ha y hy => by
    have hgy : g y = M := (Finset.mem_filter.mp hy).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hne
    have hlt : g (τ a y) < M := lt_of_le_of_ne (hmax _ (Finset.mem_univ _)) hne
    have hsum_lt : ∑ b ∈ A, digitChar (S b) * g (τ b y) < ∑ b ∈ A, digitChar (S b) * M :=
      Finset.sum_lt_sum
        (fun b hb => mul_le_mul_of_nonneg_left (hmax _ (Finset.mem_univ _)) (hpos b hb).le)
        ⟨a, ha, mul_lt_mul_of_pos_left hlt (hpos a ha)⟩
    rw [← Finset.sum_mul, hsum1, one_mul] at hsum_lt
    have heq_m : ∑ b ∈ A, digitChar (S b) * g (τ b y) = M := by
      change reducedOpY A S τ g y = M; rw [hg_fix y, hgy]
    linarith
  have hbwd : ∀ a ∈ A, ∀ y ∈ S_M, (τ a)⁻¹ y ∈ S_M := fun a ha y hy => by
    have himg_sub : S_M.image (τ a) ⊆ S_M := fun z hz => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz; exact hfwd a ha w hw
    have himg_eq : S_M.image (τ a) = S_M :=
      Finset.eq_of_subset_of_card_le himg_sub
        (by rw [Finset.card_image_of_injective S_M (τ a).injective])
    have : y ∈ S_M.image (τ a) := by rw [himg_eq]; exact hy
    obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp this
    have : (τ a)⁻¹ y = w := by rw [← hw_eq]; exact (τ a).symm_apply_apply w
    rw [this]; exact hw
  set γ : Equiv.Perm Y := (τ a₁)⁻¹ * τ a₂ * τ a₁ * (τ a₂)⁻¹
  have hγ_pres : ∀ y ∈ S_M, γ y ∈ S_M := fun y hy => by
    have h1 := hbwd a₂ ha₂ y hy
    have h2 := hfwd a₁ ha₁ _ h1
    have h3 := hfwd a₂ ha₂ _ h2
    have h4 := hbwd a₁ ha₁ _ h3
    simpa [γ, Equiv.Perm.mul_apply] using h4
  have hγ_iter : ∀ k y, y ∈ S_M → (γ^[k]) y ∈ S_M := fun k => by
    induction k with
    | zero => intro y hy; exact hy
    | succ k ih => intro y hy; rw [Function.iterate_succ_apply']; exact hγ_pres _ (ih y hy)
  have hγ_all : ∀ y : Y, g y = M := by
    have hy_mem : y_max ∈ S_M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    obtain ⟨k0, hk0⟩ := htrans y_max
    have hord_pos : 0 < orderOf γ := orderOf_pos γ
    have hpow_id : ∀ z : Y, (γ^[orderOf γ]) z = z := fun z => by
      change (γ ^ orderOf γ) z = z; rw [pow_orderOf_eq_one]; rfl
    intro y
    obtain ⟨ky, hky⟩ := htrans y
    have hstep : ∃ d : ℕ, (γ^[d]) y_max = y := by
      refine ⟨ky + k0 * (orderOf γ - 1), ?_⟩
      rw [← hk0, ← Function.iterate_add_apply,
        show ky + k0 * (orderOf γ - 1) + k0 = ky + k0 * orderOf γ by
          rw [add_assoc, show k0 * (orderOf γ - 1) + k0 = k0 * (orderOf γ - 1 + 1) by ring,
            Nat.sub_add_cancel hord_pos]]
      have hmul : ∀ n z, (γ^[n * orderOf γ]) z = z := fun n => by
        induction n with
        | zero => intro z; simp
        | succ n ih => intro z; rw [Nat.succ_mul, Function.iterate_add_apply, hpow_id, ih]
      rw [Function.iterate_add_apply, hmul k0 y₀, hky]
    obtain ⟨d, hd⟩ := hstep
    have hmem_y : y ∈ S_M := hd ▸ hγ_iter d y_max hy_mem
    exact (Finset.mem_filter.mp hmem_y).2
  have hg_const : ∀ y, g y = g y₀ := fun y => by rw [hγ_all y, hγ_all y₀]
  have hf_iter_fix : ∀ k xy, ((semidirectOp A S τ r)^[k] f) xy = f xy := fun k => by
    induction k with
    | zero => intro xy; rfl
    | succ k ih =>
        intro xy; rw [Function.iterate_succ_apply', show (semidirectOp A S τ r)^[k] f = f from funext ih, hfix]
  have hconst_iter : ∀ k (c : ℝ) (xy : X r × Y),
      ((semidirectOp A S τ r)^[k] (fun _ => c)) xy = c * ((sumXOp A S r)^[k] (fun _ => 1) xy.1) :=
    fun k c => by
      induction k with
      | zero => intro xy; simp
      | succ k ih =>
          intro xy
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          have hfn : (semidirectOp A S τ r)^[k] (fun _ => c) =
              fun p => c * ((sumXOp A S r)^[k] (fun _ => 1) p.1) := funext ih
          rw [hfn, semidirectOp_map_smul π m A S τ hS]
          rfl
  intro xy
  rw [← hf_iter_fix (r + 1) xy, semidirect_iterate_collapse π m A S τ hfib hS r f xy]
  have hm_eq : marginalProjY r f = fun _ => g y₀ := funext fun p => hg_const p.2
  rw [hm_eq, hconst_iter (r + 1) (g y₀) xy]

end Semidirect

end ProjectiveTower

end CollatzAnalytic.ProjectiveDigitErasureAlgebraBase

/- APAF Bioinformatics | ProjectiveDigitErasureAlgebraBase.lean | Approved | 2026-12-26 -/
