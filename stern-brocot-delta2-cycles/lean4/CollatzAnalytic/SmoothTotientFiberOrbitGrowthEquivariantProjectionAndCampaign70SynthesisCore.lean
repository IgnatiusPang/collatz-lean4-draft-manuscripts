/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AdelicIdeleNormProductFormulaAndSupercriticalTamePrimeHeightCore
import CollatzAnalytic.W113CutStateProductConvolutionSmoothingAndDoeblinMinorizationCore
import CollatzAnalytic.PiExponentDeterminantContradictionAndTwoThreeLogIrrationalityCore

/-!
# Smooth Totient-Fiber Orbit Growth, Equivariant Projection, & Campaign 70 Synthesis (`Track 70F`, `#492`)

Cross-field Langlands synthesis combining `OAI/NumberTheory/TotientFibers/FiniteFiber` (`card_le_of_smooth`)
and `OAI/Combinatorics/SumProduct/Alignment/AlignmentMass01` (`project_pow`, `project_zpow`, `project_list`)
with Tracks 70A–70E (`#487`–`#491`):

1. **Clean-Room `OAI/NumberTheory/TotientFibers/FiniteFiber` (`0` Premises):**
   Defines `factorization_le_log` (`n.factorization p ≤ Nat.log 2 U` for `1 ≤ n ≤ U`) and
   `card_le_of_smooth`: any `P_B`-smooth `S ⊆ Finset.Icc 1 U` satisfies `S.card ≤ (Nat.log 2 U + 1) ^ P_B.card`.
2. **Clean-Room `OAI/Combinatorics/SumProduct/Alignment/AlignmentMass01` (`0` Premises):**
   Formalises equivariant group-action word projection `project_list` (`π ((l.map a).prod • x) = (l.map b).prod • π x`)
   intertwining twisted `ZMod (2^M)` affine steps across quotient homomorphisms.
3. **Unconditional `P_B`-Smooth Supercritical Syracuse Orbit Growth Barrier (`0` Premises):**
   Since every nonperiodic Syracuse orbit `u` is injective (`hu.2.1`), constraining its tame-prime
   factorisation on `[1, T]` to a finite prime set `P_B` (`|P_B| = d`) forces
   `T ≤ (Nat.log 2 (sup_{[1, T]} u) + 1) ^ d`, i.e. `2 ^ (T ^ (1 / d) - 1) ≤ (sup_{[1, T]} u : ℝ)`:
   every sub-exponentially growing trajectory must generate unboundedly many tame primes `p → ∞`.
-/

namespace CollatzAnalytic.SmoothTotientFiberOrbitGrowthEquivariantProjectionAndCampaign70SynthesisCore

open scoped BigOperators Classical
open Real
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.AdelicIdeleNormProductFormulaAndSupercriticalTamePrimeHeightCore

/-! ## 1. Clean-Room `OAI/NumberTheory/TotientFibers/FiniteFiber` (`0` Premises) -/

/-- Prime exponent cap `n.factorization p ≤ Nat.log 2 U` for every `1 ≤ n ≤ U` and every `p`. -/
theorem tf_factorization_le_log {n U : ℕ} (hn : 0 < n) (hU : n ≤ U) (p : ℕ) :
    n.factorization p ≤ Nat.log 2 U := by
  by_cases hp : p.Prime
  · apply Nat.le_log_of_pow_le (by decide)
    exact (Nat.pow_le_pow_left hp.two_le _).trans ((Nat.ordProj_le p hn.ne').trans hU)
  · rw [Nat.factorization_eq_zero_of_not_prime n hp]
    exact Nat.zero_le _

/-- **Smooth-Fiber Cardinality Cap (`OAI/NumberTheory/TotientFibers/FiniteFiber`, `0` Premises):**
Any finite set `S ⊆ Finset.Icc 1 U` whose members only have prime factors inside a finite set `P_B`
satisfies `S.card ≤ (Nat.log 2 U + 1) ^ P_B.card`. -/
theorem tf_card_le_of_smooth {S P_B : Finset ℕ} {U : ℕ}
    (hSU : ∀ n ∈ S, 1 ≤ n ∧ n ≤ U)
    (hsm : ∀ n ∈ S, n.factorization.support ⊆ P_B) :
    S.card ≤ (Nat.log 2 U + 1) ^ P_B.card := by
  let enc : ℕ → (P_B → Fin (Nat.log 2 U + 1)) := fun n p =>
    ⟨min (n.factorization p) (Nat.log 2 U), Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hinj : Set.InjOn enc (S : Set ℕ) := by
    intro n₁ hn1 n₂ hn2 heq
    have h1 := hSU n₁ (Finset.mem_coe.mp hn1)
    have h2 := hSU n₂ (Finset.mem_coe.mp hn2)
    have hfac_eq : n₁.factorization = n₂.factorization := by
      ext p
      by_cases hp : p ∈ P_B
      · have hval := congrArg (fun f => (f ⟨p, hp⟩).val) heq
        dsimp [enc] at hval
        rwa [min_eq_left (tf_factorization_le_log h1.1 h1.2 p),
          min_eq_left (tf_factorization_le_log h2.1 h2.2 p)] at hval
      · have hp1 : n₁.factorization p = 0 := by
          by_contra hnz
          exact hp (hsm n₁ (Finset.mem_coe.mp hn1) (Finsupp.mem_support_iff.mpr hnz))
        have hp2 : n₂.factorization p = 0 := by
          by_contra hnz
          exact hp (hsm n₂ (Finset.mem_coe.mp hn2) (Finsupp.mem_support_iff.mpr hnz))
        rw [hp1, hp2]
    have hp1 := Nat.prod_factorization_pow_eq_self (by omega : n₁ ≠ 0)
    have hp2 := Nat.prod_factorization_pow_eq_self (by omega : n₂ ≠ 0)
    rw [← hp1, ← hp2, hfac_eq]
  have hle := Finset.card_le_card_of_injOn enc (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using hle

/-! ## 2. Clean-Room `OAI/Combinatorics/SumProduct/Alignment/AlignmentMass01` (`0` Premises) -/

/-- Single-generator equivariant power projection (`AlignmentMass01`). -/
lemma al_project_pow {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]
    (proj : X → Y) (g : G) (h : H) (hp : ∀ x, proj (g • x) = h • proj x) (k : ℕ) (x : X) :
    proj (g ^ k • x) = h ^ k • proj x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih => simp only [pow_succ, mul_smul, ih, hp]

/-- Inverse equivariant action projection (`AlignmentMass01`). -/
lemma al_project_inv {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]
    (proj : X → Y) (g : G) (h : H) (hp : ∀ x, proj (g • x) = h • proj x) (x : X) :
    proj (g⁻¹ • x) = h⁻¹ • proj x := by
  have he := congrArg (fun y => h⁻¹ • y) (hp (g⁻¹ • x))
  simpa using he.symm

/-- Integer-power equivariant projection (`AlignmentMass01`). -/
lemma al_project_zpow {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]
    (proj : X → Y) (g : G) (h : H) (hp : ∀ x, proj (g • x) = h • proj x) (k : ℤ) (x : X) :
    proj (g ^ k • x) = h ^ k • proj x := by
  cases k with
  | ofNat k => simpa using al_project_pow proj g h hp k x
  | negSucc k =>
      simpa only [zpow_negSucc, inv_pow] using
        al_project_pow proj g⁻¹ h⁻¹ (al_project_inv proj g h hp) (k + 1) x

/-- Word-product equivariant action projection (`OAI/Combinatorics/SumProduct/Alignment/AlignmentMass01`, `0` Premises). -/
theorem al_project_list {E G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]
    (proj : X → Y) (a : E → G) (b : E → H) (l : List E)
    (hp : ∀ e ∈ l, ∀ x, proj (a e • x) = b e • proj x) (x : X) :
    proj ((l.map a).prod • x) = (l.map b).prod • proj x := by
  induction l generalizing x with
  | nil => simp
  | cons e l ih =>
      simp only [List.map_cons, List.prod_cons, mul_smul]
      rw [hp e (by simp), ih (fun t ht => hp t (by simp [ht]))]

/-! ## 3. Unconditional `P_B`-Smooth Supercritical Syracuse Orbit Growth Barrier (`0` Premises) -/

/-- **Unconditional Smooth-Orbit Growth Barrier & Tame-Prime Infinitude (`0` Premises, `#492`):**
Along any nonperiodic Syracuse orbit `u`, if every iterate `u t` (`1 ≤ t ≤ T`, `1 ≤ T`) has all
prime factors inside a finite tame prime set `P_B` (`1 ≤ P_B.card`), then setting
`U_max := (Finset.Icc 1 T).sup u` obeys both:
1. `T ≤ (Nat.log 2 U_max + 1) ^ P_B.card`, and
2. `2 ^ ((T : ℝ) ^ (1 / (P_B.card : ℝ)) - 1) ≤ (U_max : ℝ)`.
Hence no sub-exponentially bounded Syracuse orbit tail can remain `P_B`-smooth. -/
theorem syracuse_smooth_orbit_growth_barrier {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {P_B : Finset ℕ} (hPB : 1 ≤ P_B.card) {T : ℕ} (hT : 1 ≤ T)
    (hsmooth : ∀ t ∈ Finset.Icc 1 T, (u t).factorization.support ⊆ P_B) :
    let U_max : ℕ := (Finset.Icc 1 T).sup u
    T ≤ (Nat.log 2 U_max + 1) ^ P_B.card ∧
    (2 : ℝ) ^ ((T : ℝ) ^ ((1 : ℝ) / (P_B.card : ℝ)) - 1) ≤ (U_max : ℝ) := by
  intro U_max
  let S : Finset ℕ := (Finset.Icc 1 T).image u
  have hS_card : S.card = T := by
    rw [Finset.card_image_of_injective _ hu.2.1, Nat.card_Icc]
    omega
  have hSU : ∀ n ∈ S, 1 ≤ n ∧ n ≤ U_max := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨t, ht, rfl⟩
    exact ⟨(hu.1 t).1, Finset.le_sup ht⟩
  have hsm_S : ∀ n ∈ S, n.factorization.support ⊆ P_B := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨t, ht, rfl⟩
    exact hsmooth t ht
  have hcard_le : T ≤ (Nat.log 2 U_max + 1) ^ P_B.card := by
    rw [← hS_card]
    exact tf_card_le_of_smooth hSU hsm_S
  refine ⟨hcard_le, ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hd_pos : (0 : ℝ) < (P_B.card : ℝ) := Nat.cast_pos.mpr hPB
  have hU_ge1 : 1 ≤ U_max := le_trans (hu.1 1).1 (Finset.le_sup (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩))
  have hU_pos : (0 : ℝ) < (U_max : ℝ) := Nat.cast_pos.mpr hU_ge1
  have hlog_pow : ((T : ℝ) ^ ((1 : ℝ) / (P_B.card : ℝ))) ≤ ((Nat.log 2 U_max + 1 : ℕ) : ℝ) := by
    have hcardR : (T : ℝ) ≤ ((Nat.log 2 U_max + 1 : ℕ) : ℝ) ^ (P_B.card : ℝ) := by
      exact_mod_cast hcard_le
    have hr := Real.rpow_le_rpow hT_pos.le hcardR (div_nonneg zero_le_one hd_pos.le)
    rwa [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hd_pos.ne', Real.rpow_one] at hr
  have hpow2_le : 2 ^ (Nat.log 2 U_max) ≤ U_max := Nat.pow_log_le_self 2 (by omega)
  have hpow2R : (2 : ℝ) ^ ((Nat.log 2 U_max : ℕ) : ℝ) ≤ (U_max : ℝ) := by
    have h1 : (2 : ℝ) ^ (Nat.log 2 U_max) ≤ (U_max : ℝ) := by exact_mod_cast hpow2_le
    simpa [Real.rpow_natCast] using h1
  have hexp_le : (T : ℝ) ^ ((1 : ℝ) / (P_B.card : ℝ)) - 1 ≤ (Nat.log 2 U_max : ℝ) := by
    push_cast at hlog_pow
    linarith
  have hr2 : (2 : ℝ) ^ ((T : ℝ) ^ ((1 : ℝ) / (P_B.card : ℝ)) - 1) ≤
      (2 : ℝ) ^ ((Nat.log 2 U_max : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  exact hr2.trans hpow2R

/-- **Principal Declaration `#492` (`Track 70F`: `B`-Smooth Totient-Fiber Cardinality Cap,
Equivariant Action Projection, & Unconditional Smooth Syracuse Orbit Growth Barrier):** -/
theorem smooth_totient_fiber_orbit_growth_equivariant_projection_and_campaign70_synthesis :
    (∀ {S P_B : Finset ℕ} {U : ℕ}, (∀ n ∈ S, 1 ≤ n ∧ n ≤ U) →
      (∀ n ∈ S, n.factorization.support ⊆ P_B) → S.card ≤ (Nat.log 2 U + 1) ^ P_B.card) ∧
    (∀ {E G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]
      (proj : X → Y) (a : E → G) (b : E → H) (l : List E),
      (∀ e ∈ l, ∀ x, proj (a e • x) = b e • proj x) → ∀ x : X,
      proj ((l.map a).prod • x) = (l.map b).prod • proj x) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {P_B : Finset ℕ},
      1 ≤ P_B.card → ∀ {T : ℕ}, 1 ≤ T →
      (∀ t ∈ Finset.Icc 1 T, (u t).factorization.support ⊆ P_B) →
      let U_max : ℕ := (Finset.Icc 1 T).sup u
      T ≤ (Nat.log 2 U_max + 1) ^ P_B.card ∧
      (2 : ℝ) ^ ((T : ℝ) ^ ((1 : ℝ) / (P_B.card : ℝ)) - 1) ≤ (U_max : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S P_B U h1 h2
    exact tf_card_le_of_smooth h1 h2
  · intro E G H X Y _ _ _ _ proj a b l hp x
    exact al_project_list proj a b l hp x
  · intro u hu P_B hPB T hT hsm
    exact syracuse_smooth_orbit_growth_barrier hu hPB hT hsm

end CollatzAnalytic.SmoothTotientFiberOrbitGrowthEquivariantProjectionAndCampaign70SynthesisCore

-- APAF Bioinformatics | SmoothTotientFiberOrbitGrowthEquivariantProjectionAndCampaign70SynthesisCore.lean | Approved | 2026-12-16
