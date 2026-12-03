/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic

/-!
# Soundness and Non-Missed-Opportunity Theorems for Collatz Invariant Filtering (`InvariantFilterSoundness`)

Formalises the exact mathematical soundness of the four certificate-producing refutation filters
used by `invariant-discovery-lab/rust_sieve`, together with the two formal non-missed-opportunity
scope boundaries proving why certain approximate or affine methods cannot permanently blacklist
candidates:

1. **`E-Gate` Exact Twin-Collision (`exact_twin_collision_no_false_rejection`):**
   If a feature map `Φ : α → β` maps a genuine Collatz target `a` and a counterexample foil `b`
   to the same value `Φ a = Φ b`, **no** predicate `P : β → Prop` (even arbitrarily non-linear)
   can simultaneously accept `a` and reject `b`.
2. **`E-Gate` Convex-Hull Affine Obstruction & Non-Linear Scope Boundary:**
   - `convex_hull_overlap_blocks_affine_separation`: if a foil feature vector `u : Fin d → ℚ`
     lies in the rational convex hull of valid feature vectors `v : Fin m → Fin d → ℚ`, no affine
     functional `x ↦ c₀ + ∑ j, w j * x j` can satisfy `L (v i) ≤ 0 < L u`.
   - `nonlinear_escapes_convex_hull_witness`: concrete `1`-dimensional rational witness proving
     that non-linear predicates (`(x 0) ^ 2 = 1`) **can** still separate `v` from its midpoint `u`,
     justifying restricting `ConvexHullAffineObstruction` strictly to the affine/convex class.
3. **`F-Gate` Exact Foil Counterexample (`concrete_foil_counterexample_sound` &
   `int_non_divisibility_of_lt_natAbs`):**
   Exact integer/rational foil counterexamples and sub-modulus non-divisibility `0 < |val| < D → ¬ D ∣ val`
   validly refute universal invariant claims.
4. **`L-Gate` Exact Karp/Farkas Cycle Obstruction & Finite-Horizon Quarantine Boundary:**
   - `chainSum_potential_diff_telescopes` & `nonneg_state_cycle_blocks_all_gauge_potentials`:
     if a state transition graph contains a closed cycle with non-negative `chainSum g s₀ path s₀ ≥ 0`,
     no rational potential corrector `φ : S → ℚ` can render every edge strictly decreasing.
   - `finite_horizon_slope_not_sound_barrier`: concrete quadratic polynomial negative on `[1, 199]`
     yet strictly positive for all `N ≥ 201`, justifying quarantining rather than permanently
     blacklisting finite-horizon empirical bit-slope warnings.
5. **`RefutationCert` & `certified_refutation_soundness`:**
   Unified soundness theorem packaging all four exact refutation certificates.
-/

namespace InvariantFilterSoundness

open scoped BigOperators

/-! ## 1. `E-Gate`: Exact Twin-Collision & Convex-Hull Affine Soundness -/

/-- **Gate 1a (Exact Twin-Collision Pointwise Soundness):**
if `Φ a = Φ b`, no predicate `P : β → Prop` can hold at `Φ a` and fail at `Φ b`. -/
theorem exact_twin_collision_no_false_rejection
    {α β : Type*} (Φ : α → β) {a b : α} (heq : Φ a = Φ b) (P : β → Prop) :
    ¬ (P (Φ a) ∧ ¬ P (Φ b)) := by
  intro h
  exact h.2 (heq ▸ h.1)

/-- **Gate 1a (Universal Vocabulary Twin-Collision Soundness):**
whenever some valid target `a` and foil `b` collide under `Φ`, **no** arbitrary predicate
`P : β → Prop` can separate `Valid` from `Foil` through `Φ`. -/
theorem exact_twin_collision_blocks_all_predicates
    {α β : Type*} (Valid Foil : α → Prop) (Φ : α → β)
    (hcoll : ∃ a b, Valid a ∧ Foil b ∧ Φ a = Φ b) :
    ∀ P : β → Prop, ¬ ((∀ a, Valid a → P (Φ a)) ∧ (∀ b, Foil b → ¬ P (Φ b))) := by
  intro P hsep
  rcases hcoll with ⟨a, b, ha, hb, heq⟩
  exact exact_twin_collision_no_false_rejection Φ heq P ⟨hsep.1 a ha, hsep.2 b hb⟩

/-- **Gate 1b (Exact Rational Convex-Hull Overlap Blocks All Affine Separations):**
if `u : Fin d → ℚ` lies in the convex hull of `v : Fin m → Fin d → ℚ` (`0 ≤ lam i`, `∑ i, lam i = 1`),
then no affine functional `L x := c₀ + ∑ j, w j * x j` can satisfy `∀ i, L (v i) ≤ 0` and `0 < L u`. -/
theorem convex_hull_overlap_blocks_affine_separation
    {m d : ℕ} (v : Fin m → Fin d → ℚ) (u : Fin d → ℚ) (lam : Fin m → ℚ)
    (hnonneg : ∀ i, 0 ≤ lam i)
    (hsum1 : ∑ i : Fin m, lam i = 1)
    (hconv : ∀ j : Fin d, u j = ∑ i : Fin m, lam i * v i j) :
    ∀ (c₀ : ℚ) (w : Fin d → ℚ),
      ¬ ((∀ i : Fin m, c₀ + ∑ j : Fin d, w j * v i j ≤ 0) ∧
         0 < c₀ + ∑ j : Fin d, w j * u j) := by
  intro c₀ w hsep
  rcases hsep with ⟨hle, hgt⟩
  have hlin : c₀ + ∑ j : Fin d, w j * u j =
      ∑ i : Fin m, lam i * (c₀ + ∑ j : Fin d, w j * v i j) := by
    calc c₀ + ∑ j : Fin d, w j * u j
        = (∑ i : Fin m, lam i) * c₀ + ∑ j : Fin d, w j * ∑ i : Fin m, lam i * v i j := by
          rw [hsum1, one_mul]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hconv j]
      _ = ∑ i : Fin m, lam i * c₀ + ∑ j : Fin d, ∑ i : Fin m, lam i * (w j * v i j) := by
          rw [Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin m, lam i * c₀ + ∑ i : Fin m, ∑ j : Fin d, lam i * (w j * v i j) := by
          congr 1
          exact Finset.sum_comm
      _ = ∑ i : Fin m, (lam i * c₀ + lam i * ∑ j : Fin d, w j * v i j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ i : Fin m, lam i * (c₀ + ∑ j : Fin d, w j * v i j) := by
          refine Finset.sum_congr rfl fun i _ => by ring
  have hle_zero : ∑ i : Fin m, lam i * (c₀ + ∑ j : Fin d, w j * v i j) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => ?_
    exact mul_nonpos_of_nonneg_of_nonpos (hnonneg i) (hle i)
  linarith

/-- **Gate 1b Scope Boundary (Non-Linear Separation Escapes Convex-Hull Overlap):**
witnesses a rational convex-hull midpoint overlap `(v, u)` where a non-linear predicate
`P x := (x 0) ^ 2 = 1` still cleanly separates every `v i` from `u`. Therefore `ConvexHullAffineObstruction`
must only blacklist affine/convex functionals of `Φ` and never discard non-linear transforms. -/
theorem nonlinear_escapes_convex_hull_witness :
    ∃ (v : Fin 2 → Fin 1 → ℚ) (u : Fin 1 → ℚ) (lam : Fin 2 → ℚ) (P : (Fin 1 → ℚ) → Prop),
      (∀ i : Fin 2, 0 ≤ lam i) ∧
      (∑ i : Fin 2, lam i = 1) ∧
      (∀ j : Fin 1, u j = ∑ i : Fin 2, lam i * v i j) ∧
      (∀ i : Fin 2, P (v i)) ∧
      ¬ P u := by
  refine ⟨fun i _ => if i = 0 then (-1 : ℚ) else 1, fun _ => 0, fun _ => (1 / 2 : ℚ),
    fun x => (x 0) ^ 2 = 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    norm_num
  · simp
  · intro j
    simp
  · intro i
    fin_cases i <;> norm_num
  · norm_num

/-! ## 2. `F-Gate`: Exact Foil Counterexamples & Sub-Modulus Divisibility -/

/-- **Gate 2 (Exact Concrete Foil Counterexample Soundness):**
a single verified counterexample `b` satisfying `Foil b` and failing `Claim b` refutes `∀ x, Foil x → Claim x`. -/
theorem concrete_foil_counterexample_sound
    {α : Type*} (Foil Claim : α → Prop)
    (hce : ∃ b : α, Foil b ∧ ¬ Claim b) :
    ¬ (∀ x : α, Foil x → Claim x) := by
  intro hall
  rcases hce with ⟨b, hb_foil, hb_neg⟩
  exact hb_neg (hall b hb_foil)

/-- **Gate 2 (Sub-Modulus Integer Non-Divisibility Soundness):**
whenever `0 < val.natAbs < D`, integer `D` cannot divide `val`. -/
theorem int_non_divisibility_of_lt_natAbs (D : ℕ) {val : ℤ}
    (hpos : 0 < val.natAbs) (hlt : val.natAbs < D) :
    ¬ ((D : ℤ) ∣ val) := by
  intro hdvd
  have hnat : D ∣ val.natAbs := Int.natCast_dvd.mp hdvd
  exact absurd (Nat.le_of_dvd hpos hnat) (not_le_of_gt hlt)

/-! ## 3. `L-Gate`: Karp/Farkas Cycle Telescoping & Quarantine Boundary -/

/-- Edge weight sum along the transition chain `start → mid₁ → ... → finish`. -/
def chainSum {S : Type*} (f : S → S → ℚ) (start : S) : List S → S → ℚ
  | [], finish => f start finish
  | mid :: rest, finish => f start mid + chainSum f mid rest finish

/-- Strict negativity predicate on every edge along `start → mid₁ → ... → finish`. -/
def AllEdgesNeg {S : Type*} (h : S → S → ℚ) (start : S) : List S → S → Prop
  | [], finish => h start finish < 0
  | mid :: rest, finish => h start mid < 0 ∧ AllEdgesNeg h mid rest finish

/-- Exact telescoping identity for potential differences `φ v - φ u` along any path. -/
theorem chainSum_potential_diff_telescopes {S : Type*} (φ : S → ℚ)
    (start : S) (path : List S) (finish : S) :
    chainSum (fun u v => φ v - φ u) start path finish = φ finish - φ start := by
  induction path generalizing start with
  | nil => simp [chainSum]
  | cons mid rest ih =>
    simp only [chainSum, ih mid]
    ring

/-- Additivity of `chainSum` under pointwise addition of edge weights. -/
theorem chainSum_add {S : Type*} (g h : S → S → ℚ)
    (start : S) (path : List S) (finish : S) :
    chainSum (fun u v => g u v + h u v) start path finish =
      chainSum g start path finish + chainSum h start path finish := by
  induction path generalizing start with
  | nil => simp [chainSum]
  | cons mid rest ih =>
    simp only [chainSum, ih mid]
    ring

/-- Any chain with strictly negative edges has strictly negative `chainSum`. -/
theorem chainSum_neg_of_allEdgesNeg {S : Type*} (h : S → S → ℚ)
    (start : S) (path : List S) (finish : S)
    (hneg : AllEdgesNeg h start path finish) :
    chainSum h start path finish < 0 := by
  induction path generalizing start with
  | nil => simpa [AllEdgesNeg, chainSum] using hneg
  | cons mid rest ih =>
    simp only [AllEdgesNeg] at hneg
    simp only [chainSum]
    linarith [ih mid hneg.2]

/-- **Gate 3a (Exact Karp/Farkas State-Cycle Telescoping Soundness):**
whenever a finite-state graph admits a closed cycle `(s₀, path, s₀)` with non-negative weight
`0 ≤ chainSum g s₀ path s₀`, **no** rational gauge potential `φ : S → ℚ` can make every edge
`g u v + (φ v - φ u)` strictly negative around that cycle. -/
theorem nonneg_state_cycle_blocks_all_gauge_potentials
    {S : Type*} (g : S → S → ℚ) (s₀ : S) (path : List S)
    (hcycle : 0 ≤ chainSum g s₀ path s₀) :
    ∀ φ : S → ℚ, ¬ AllEdgesNeg (fun u v => g u v + (φ v - φ u)) s₀ path s₀ := by
  intro φ hall_neg
  have hsum_neg := chainSum_neg_of_allEdgesNeg (fun u v => g u v + (φ v - φ u)) s₀ path s₀ hall_neg
  rw [chainSum_add g (fun u v => φ v - φ u) s₀ path s₀,
    chainSum_potential_diff_telescopes φ s₀ path s₀, sub_self, add_zero] at hsum_neg
  linarith

/-- **Gate 3b Quarantine Boundary (`finite_horizon_slope_not_sound_barrier`):**
exhibits a function strictly negative for every `1 ≤ N ≤ 199` yet strictly positive for all `N ≥ 201`,
proving why empirical finite-horizon bit-slope checks must quarantine rather than permanently blacklist. -/
theorem finite_horizon_slope_not_sound_barrier :
    ∃ f : ℕ → ℤ, (∀ N : ℕ, 1 ≤ N → N ≤ 199 → f N < 0) ∧ (∀ N : ℕ, 201 ≤ N → 0 < f N) := by
  refine ⟨fun N => (N : ℤ) ^ 2 - 200 * (N : ℤ), ?_, ?_⟩
  · intro N h1 h199
    have hZ1 : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast h1
    have hZ199 : (N : ℤ) ≤ 199 := by exact_mod_cast h199
    nlinarith
  · intro N h201
    have hZ201 : (201 : ℤ) ≤ (N : ℤ) := by exact_mod_cast h201
    nlinarith

/-! ## 4. Unified Refutation Certificate Soundness Theorem -/

/-- Exact machine-checkable certificate types emitted by `invariant-discovery-lab/rust_sieve`. -/
inductive RefutationCert where
  | exactTwinCollision :
      {α β : Type} → (Valid Foil : α → Prop) → (Φ : α → β) →
      (∃ a b, Valid a ∧ Foil b ∧ Φ a = Φ b) → RefutationCert
  | convexHullAffine :
      {m d : ℕ} → (v : Fin m → Fin d → ℚ) → (u : Fin d → ℚ) → (lam : Fin m → ℚ) →
      (∀ i, 0 ≤ lam i) → (∑ i : Fin m, lam i = 1) → (∀ j : Fin d, u j = ∑ i : Fin m, lam i * v i j) →
      RefutationCert
  | concreteFoil :
      {α : Type} → (Foil Claim : α → Prop) → (∃ b, Foil b ∧ ¬ Claim b) → RefutationCert
  | nonnegStateCycle :
      {S : Type} → (g : S → S → ℚ) → (s₀ : S) → (path : List S) →
      0 ≤ chainSum g s₀ path s₀ → RefutationCert

/-- Intended universal impossibility claim proven by a [`RefutationCert`]. -/
def CertRefutesClaim : RefutationCert → Prop
  | .exactTwinCollision Valid Foil Φ _ =>
      ∀ P : _ → Prop, ¬ ((∀ a, Valid a → P (Φ a)) ∧ (∀ b, Foil b → ¬ P (Φ b)))
  | .convexHullAffine v u _ _ _ _ =>
      ∀ (c₀ : ℚ) (w : Fin _ → ℚ),
        ¬ ((∀ i, c₀ + ∑ j, w j * v i j ≤ 0) ∧ 0 < c₀ + ∑ j, w j * u j)
  | .concreteFoil Foil Claim _ =>
      ¬ (∀ x, Foil x → Claim x)
  | .nonnegStateCycle g s₀ path _ =>
      ∀ φ : _ → ℚ, ¬ AllEdgesNeg (fun u v => g u v + (φ v - φ u)) s₀ path s₀

/-- **Master Soundness Theorem (`certified_refutation_soundness`):**
every [`RefutationCert`] emitted by the four exact gates rigorously implies [`CertRefutesClaim`],
with zero false rejections within each certificate's formal scope. -/
theorem certified_refutation_soundness (cert : RefutationCert) : CertRefutesClaim cert := by
  cases cert with
  | exactTwinCollision Valid Foil Φ hcoll =>
      exact exact_twin_collision_blocks_all_predicates Valid Foil Φ hcoll
  | convexHullAffine v u lam hnonneg hsum1 hconv =>
      exact convex_hull_overlap_blocks_affine_separation v u lam hnonneg hsum1 hconv
  | concreteFoil Foil Claim hce =>
      exact concrete_foil_counterexample_sound Foil Claim hce
  | nonnegStateCycle g s₀ path hcycle =>
      exact nonneg_state_cycle_blocks_all_gauge_potentials g s₀ path hcycle

end InvariantFilterSoundness
