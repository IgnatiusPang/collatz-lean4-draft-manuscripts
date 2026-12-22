/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Mod-`Q` Collatz Quotient Digraph Isomorphism & De Bruijn Conjugacy (`#618` Base)

Establishes the universal spectral and combinatorial invariance of mod-`Q` Collatz 2-lift
quotient digraphs (`DE-0316`, Round 12):

1. Abstract `FiniteDigraph`, `vertexAdjMatrix`, directed non-backtracking `hashimotoMatrix`
   (forbidding proper backtracking `u -> v -> u` with `u ≠ v`, retaining self-loop transitions),
   and `DigraphIso` preserving `Matrix.charpoly`, the Bass-Ihara reciprocal zeta determinant
   `det (1 - u • H)` over every commutative ring `R`, and every closed-walk trace `Tr(H ^ k)`.
2. Exact trace-squared identity `Tr(H ^ 2) = ∑ v, (A v v) ^ 2`.
3. Unified `modQCollatzDigraph a c Q` matching `build_modq_collatz_digraph` for both even `Q`
   (simple-graph subtype `{ (x, y) // 2 * y = rhs(x) }`, handling branch swaps) and odd `Q`
   (`ZMod Q × Fin 2`, preserving parallel edges).
4. Explicit `φ_c(x) = c * x mod Q` digraph isomorphism for every `Q ≥ 2` and every `c : ℤ`
   with `Nat.Coprime c.natAbs Q`.
5. Exact `k`-step parity-vector conjugacy between `modQCollatzDigraph a c (2 ^ n)` and the
   De Bruijn digraph `dB(2, n)` for every `n ≥ 1` and all odd `a, c : ℤ`.

Honest scope: foundational base for Side-B barrier `#618` (`collatz_conjecture_closed = False`).
Does **not** close the Collatz conjecture.
-/

namespace CollatzAnalytic.ModQCollatzQuotientIsomorphismBase

noncomputable section

open scoped BigOperators Classical Matrix Polynomial

/-! ## 1. Abstract Finite Multidigraphs, Hashimoto Matrix, & Spectral Invariance -/

/-- Finite directed multigraph with explicit vertex and edge types. -/
structure FiniteDigraph where
  V : Type
  E : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  [fintypeE : Fintype E]
  [decEqE : DecidableEq E]
  tail : E → V
  head : E → V

attribute [instance] FiniteDigraph.fintypeV FiniteDigraph.decEqV FiniteDigraph.fintypeE FiniteDigraph.decEqE
/-- Directed vertex adjacency matrix counting parallel edges from `u` to `v`. -/
def vertexAdjMatrix (G : FiniteDigraph) : Matrix G.V G.V ℤ :=
  fun u v => ((Finset.univ.filter fun e : G.E => G.tail e = u ∧ G.head e = v).card : ℤ)
/-- Directed Hashimoto non-backtracking matrix forbidding proper `u -> v -> u` (`u ≠ v`),
matching `build_directed_hashimoto_adj` in `ihara_hashimoto_ops.py`. -/
def hashimotoMatrix (G : FiniteDigraph) : Matrix G.E G.E ℤ :=
  fun e₁ e₂ => if G.head e₁ = G.tail e₂ ∧ (G.tail e₁ = G.head e₁ ∨ G.head e₂ ≠ G.tail e₁) then 1 else 0
/-- Directed multidigraph isomorphism preserving edge incidence. -/
structure DigraphIso (G₁ G₂ : FiniteDigraph) where
  vEquiv : G₁.V ≃ G₂.V
  eEquiv : G₁.E ≃ G₂.E
  map_tail : ∀ e : G₁.E, G₂.tail (eEquiv e) = vEquiv (G₁.tail e)
  map_head : ∀ e : G₁.E, G₂.head (eEquiv e) = vEquiv (G₁.head e)
/-- Identity digraph isomorphism. -/
def DigraphIso.refl (G : FiniteDigraph) : DigraphIso G G := ⟨Equiv.refl G.V, Equiv.refl G.E, fun _ => rfl, fun _ => rfl⟩
/-- Symmetry of digraph isomorphism. -/
def DigraphIso.symm {G₁ G₂ : FiniteDigraph} (iso : DigraphIso G₁ G₂) : DigraphIso G₂ G₁ where
  vEquiv := iso.vEquiv.symm
  eEquiv := iso.eEquiv.symm
  map_tail := fun e => by apply iso.vEquiv.injective; rw [Equiv.apply_symm_apply, ← iso.map_tail, Equiv.apply_symm_apply]
  map_head := fun e => by apply iso.vEquiv.injective; rw [Equiv.apply_symm_apply, ← iso.map_head, Equiv.apply_symm_apply]

/-- Transitivity of digraph isomorphism. -/
def DigraphIso.trans {G₁ G₂ G₃ : FiniteDigraph}
    (i₁ : DigraphIso G₁ G₂) (i₂ : DigraphIso G₂ G₃) : DigraphIso G₁ G₃ where
  vEquiv := i₁.vEquiv.trans i₂.vEquiv
  eEquiv := i₁.eEquiv.trans i₂.eEquiv
  map_tail := fun e => by simp [Equiv.trans_apply, i₂.map_tail, i₁.map_tail]
  map_head := fun e => by simp [Equiv.trans_apply, i₂.map_head, i₁.map_head]

lemma digraphIso_vertexAdj_reindex {G₁ G₂ : FiniteDigraph} (iso : DigraphIso G₁ G₂) :
    Matrix.reindex iso.vEquiv iso.vEquiv (vertexAdjMatrix G₁) = vertexAdjMatrix G₂ := by
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, vertexAdjMatrix]
  congr 1
  refine Finset.card_bij (fun e _ => iso.eEquiv e) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    refine ⟨?_, ?_⟩
    · rw [iso.map_tail, he.1, Equiv.apply_symm_apply]
    · rw [iso.map_head, he.2, Equiv.apply_symm_apply]
  · intro _ _ _ _ h; exact iso.eEquiv.injective h
  · intro e' he'
    refine ⟨iso.eEquiv.symm e', ?_, Equiv.apply_symm_apply _ _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
    exact ⟨by rw [show G₁.tail (iso.eEquiv.symm e') = iso.vEquiv.symm (G₂.tail e') from iso.symm.map_tail e', he'.1],
      by rw [show G₁.head (iso.eEquiv.symm e') = iso.vEquiv.symm (G₂.head e') from iso.symm.map_head e', he'.2]⟩

lemma digraphIso_hashimoto_reindex {G₁ G₂ : FiniteDigraph} (iso : DigraphIso G₁ G₂) :
    Matrix.reindex iso.eEquiv iso.eEquiv (hashimotoMatrix G₁) = hashimotoMatrix G₂ := by
  ext e₁ e₂
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hashimotoMatrix]
  have ht : ∀ e : G₂.E, G₁.tail (iso.eEquiv.symm e) = iso.vEquiv.symm (G₂.tail e) := iso.symm.map_tail
  have hh : ∀ e : G₂.E, G₁.head (iso.eEquiv.symm e) = iso.vEquiv.symm (G₂.head e) := iso.symm.map_head
  have hcond :
      (G₁.head (iso.eEquiv.symm e₁) = G₁.tail (iso.eEquiv.symm e₂) ∧
        (G₁.tail (iso.eEquiv.symm e₁) = G₁.head (iso.eEquiv.symm e₁) ∨
          G₁.head (iso.eEquiv.symm e₂) ≠ G₁.tail (iso.eEquiv.symm e₁))) ↔
      (G₂.head e₁ = G₂.tail e₂ ∧
        (G₂.tail e₁ = G₂.head e₁ ∨ G₂.head e₂ ≠ G₂.tail e₁)) := by
    rw [ht e₁, hh e₁, ht e₂, hh e₂]
    simp only [ne_eq, iso.vEquiv.symm.injective.eq_iff]
  simp only [hcond]

lemma trace_reindex_self {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (e : α ≃ β) (M : Matrix α α R) :
    Matrix.trace (Matrix.reindex e e M) = Matrix.trace M := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i => M i i)

lemma digraphIso_charpoly_eq {G₁ G₂ : FiniteDigraph} (iso : DigraphIso G₁ G₂) :
    (vertexAdjMatrix G₂).charpoly = (vertexAdjMatrix G₁).charpoly ∧
    (hashimotoMatrix G₂).charpoly = (hashimotoMatrix G₁).charpoly := by
  refine ⟨?_, ?_⟩
  · rw [← digraphIso_vertexAdj_reindex iso, Matrix.charpoly_reindex]
  · rw [← digraphIso_hashimoto_reindex iso, Matrix.charpoly_reindex]

lemma digraphIso_ihara_det_eq {G₁ G₂ : FiniteDigraph} (iso : DigraphIso G₁ G₂)
    {R : Type*} [CommRing R] (u : R) :
    (1 - u • (hashimotoMatrix G₂).map (Int.castRingHom R)).det =
    (1 - u • (hashimotoMatrix G₁).map (Int.castRingHom R)).det := by
  have hre : Matrix.reindex iso.eEquiv iso.eEquiv
      ((1 : Matrix G₁.E G₁.E R) - u • (hashimotoMatrix G₁).map (Int.castRingHom R)) =
      (1 : Matrix G₂.E G₂.E R) - u • (hashimotoMatrix G₂).map (Int.castRingHom R) := by
    ext e₁ e₂
    have hH := congrFun (congrFun (digraphIso_hashimoto_reindex iso) e₁) e₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      iso.eEquiv.symm.injective.eq_iff] at hH ⊢
    rw [← hH]
  rw [← hre, Matrix.det_reindex_self]

lemma digraphIso_trace_pow_eq {G₁ G₂ : FiniteDigraph} (iso : DigraphIso G₁ G₂) (k : ℕ) :
    Matrix.trace ((vertexAdjMatrix G₂) ^ k) = Matrix.trace ((vertexAdjMatrix G₁) ^ k) ∧
    Matrix.trace ((hashimotoMatrix G₂) ^ k) = Matrix.trace ((hashimotoMatrix G₁) ^ k) := by
  refine ⟨?_, ?_⟩
  · have hpow : (Matrix.reindexAlgEquiv ℤ ℤ iso.vEquiv) ((vertexAdjMatrix G₁) ^ k) =
        (vertexAdjMatrix G₂) ^ k := by
      rw [map_pow]; congr 1; exact digraphIso_vertexAdj_reindex iso
    rw [← hpow]; exact trace_reindex_self iso.vEquiv _
  · have hpow : (Matrix.reindexAlgEquiv ℤ ℤ iso.eEquiv) ((hashimotoMatrix G₁) ^ k) =
        (hashimotoMatrix G₂) ^ k := by
      rw [map_pow]; congr 1; exact digraphIso_hashimoto_reindex iso
    rw [← hpow]; exact trace_reindex_self iso.eEquiv _

/-- Exact `k = 2` trace identity: proper backtracking `u -> v -> u` (`u ≠ v`) vanishes, so
`Tr(H ^ 2)` counts strictly pairs of self-loops at each vertex. -/
theorem hashimoto_trace_sq_eq_sum_diag_sq (G : FiniteDigraph) :
    Matrix.trace ((hashimotoMatrix G) ^ 2) = ∑ v : G.V, (vertexAdjMatrix G v v) ^ 2 := by
  rw [pow_two]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hashimotoMatrix]
  have hterm : ∀ e₁ e₂ : G.E,
      (if G.head e₁ = G.tail e₂ ∧ (G.tail e₁ = G.head e₁ ∨ G.head e₂ ≠ G.tail e₁)
        then (1 : ℤ) else 0) *
      (if G.head e₂ = G.tail e₁ ∧ (G.tail e₂ = G.head e₂ ∨ G.head e₁ ≠ G.tail e₂)
        then (1 : ℤ) else 0) =
      if (G.tail e₁ = G.head e₁ ∧ G.tail e₂ = G.head e₂ ∧ G.tail e₁ = G.tail e₂)
        then 1 else 0 := fun e₁ e₂ => by
    by_cases h : G.tail e₁ = G.head e₁ ∧ G.tail e₂ = G.head e₂ ∧ G.tail e₁ = G.tail e₂
    · rw [ite_eq_left h]
      have h1 : G.head e₁ = G.tail e₂ ∧ (G.tail e₁ = G.head e₁ ∨ G.head e₂ ≠ G.tail e₁) :=
        ⟨by rw [← h.1, h.2.2], Or.inl h.1⟩
      have h2 : G.head e₂ = G.tail e₁ ∧ (G.tail e₂ = G.head e₂ ∨ G.head e₁ ≠ G.tail e₂) :=
        ⟨by rw [← h.2.1, ← h.2.2], Or.inl h.2.1⟩
      rw [ite_eq_left h1, ite_eq_left h2, mul_one]
    · rw [ite_eq_right h]
      by_cases h1 : G.head e₁ = G.tail e₂ ∧ (G.tail e₁ = G.head e₁ ∨ G.head e₂ ≠ G.tail e₁)
      · by_cases h2 : G.head e₂ = G.tail e₁ ∧ (G.tail e₂ = G.head e₂ ∨ G.head e₁ ≠ G.tail e₂)
        · exfalso
          have hself1 : G.tail e₁ = G.head e₁ := by
            rcases h1.2 with ha | hb
            · exact ha
            · exact absurd h2.1 hb
          have hself2 : G.tail e₂ = G.head e₂ := by
            rcases h2.2 with ha | hb
            · exact ha
            · exact absurd h1.1 hb
          exact h ⟨hself1, hself2, by rw [hself1, h1.1]⟩
        · rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  simp_rw [hterm]
  have hrow : ∀ e₁ : G.E,
      (∑ e₂ : G.E,
        if G.tail e₁ = G.head e₁ ∧ G.tail e₂ = G.head e₂ ∧ G.tail e₁ = G.tail e₂
        then (1 : ℤ) else 0) =
      ∑ v : G.V, (if G.tail e₁ = v ∧ G.head e₁ = v then (1 : ℤ) else 0) * vertexAdjMatrix G v v :=
    fun e₁ => by
      by_cases hs : G.tail e₁ = G.head e₁
      · rw [Finset.sum_eq_single (G.tail e₁)]
        · simp only [true_and, hs.symm, ↓reduceIte, one_mul, vertexAdjMatrix]
          rw [Finset.sum_boole]
          exact_mod_cast congrArg Finset.card (by
            ext e₂
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨h2, heq⟩ => ⟨heq.symm, h2 ▸ heq.symm⟩, fun ⟨ht, hh⟩ => ⟨ht.trans hh.symm, ht.symm⟩⟩ :
            (Finset.univ.filter fun e₂ : G.E => G.tail e₂ = G.head e₂ ∧ G.tail e₁ = G.tail e₂) =
            (Finset.univ.filter fun e₂ : G.E => G.tail e₂ = G.tail e₁ ∧ G.head e₂ = G.tail e₁))
        · intro v _ hv
          simp [hv.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hl : (∑ e₂ : G.E,
            if G.tail e₁ = G.head e₁ ∧ G.tail e₂ = G.head e₂ ∧ G.tail e₁ = G.tail e₂
            then (1 : ℤ) else 0) = 0 :=
          Finset.sum_eq_zero fun _ _ => by simp [hs]
        have hr : (∑ v : G.V,
            (if G.tail e₁ = v ∧ G.head e₁ = v then (1 : ℤ) else 0) * vertexAdjMatrix G v v) = 0 :=
          Finset.sum_eq_zero fun v _ => by
            have : ¬ (G.tail e₁ = v ∧ G.head e₁ = v) := fun ⟨h1, h2⟩ => hs (h1.trans h2.symm)
            simp [this]
        rw [hl, hr]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_mul, Finset.sum_boole]
  simp [vertexAdjMatrix, sq]

/-! ## 2. Mod-`Q` Collatz 2-Lift Quotient Digraph & `φ_c` Isomorphism -/

/-- Odd-modulus `2Q`-edge Collatz 2-lift multidigraph on `ZMod Q`. -/
def modQCollatzDigraphOdd (a c : ℤ) (Q : ℕ) [NeZero Q] : FiniteDigraph where
  V := ZMod Q
  E := ZMod Q × Fin 2
  tail := Prod.fst
  head := fun e =>
    if e.2 = 0 then e.1 * (2 : ZMod Q)⁻¹
    else ((a : ZMod Q) * e.1 + (c : ZMod Q)) * (2 : ZMod Q)⁻¹

/-- Even-modulus edge relation `2 * y ≡ if x odd then a * x + c else x (mod Q)`. -/
def evenEdgeRel (a c : ℤ) (Q : ℕ) (x y : ZMod Q) : Prop :=
  (2 : ZMod Q) * y = if x.val % 2 = 1 then (a : ZMod Q) * x + (c : ZMod Q) else x

/-- Even-modulus Collatz 2-lift digraph on `ZMod Q` (handles `φ_c` branch swaps cleanly). -/
def modQCollatzDigraphEven (a c : ℤ) (Q : ℕ) [NeZero Q] : FiniteDigraph where
  V := ZMod Q
  E := { p : ZMod Q × ZMod Q // evenEdgeRel a c Q p.1 p.2 }
  tail := fun e => e.1.1
  head := fun e => e.1.2

/-- Unified mod-`Q` Collatz 2-lift quotient digraph matching `build_modq_collatz_digraph`. -/
def modQCollatzDigraph (a c : ℤ) (Q : ℕ) [NeZero Q] : FiniteDigraph :=
  if Even Q then modQCollatzDigraphEven a c Q else modQCollatzDigraphOdd a c Q

private lemma zmod_two_mul_unit_val_mod_two {Q : ℕ} [NeZero Q] (hQ : Even Q) {c : ℤ}
    (hcop : Nat.Coprime c.natAbs Q) (x : ZMod Q) :
    (((c : ZMod Q) * x).val) % 2 = x.val % 2 := by
  have hodd_c : c % 2 = 1 := by
    by_contra h
    have h2c : 2 ∣ c.natAbs := by omega
    rcases hQ with ⟨hQ2, hh⟩
    have h2Q : 2 ∣ Q := ⟨hQ2, by omega⟩
    have h2g : 2 ∣ Nat.gcd c.natAbs Q := Nat.dvd_gcd h2c h2Q
    rw [hcop.gcd_eq_one] at h2g; omega
  have h2dvdQ : (2 : ℤ) ∣ (Q : ℤ) := by
    rcases hQ with ⟨hQ2, hh⟩; exact ⟨hQ2, by omega⟩
  have heq : (((c : ZMod Q) * x).val : ℤ) ≡ c * (x.val : ℤ) [ZMOD (Q : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp
  have hmod2 : (((c : ZMod Q) * x).val : ℤ) ≡ c * (x.val : ℤ) [ZMOD 2] :=
    heq.of_dvd h2dvdQ
  have hm : (((c : ZMod Q) * x).val : ℤ) % 2 = (c * (x.val : ℤ)) % 2 := hmod2
  rw [Int.mul_emod, hodd_c, one_mul, Int.emod_emod] at hm
  exact_mod_cast hm

private lemma isUnit_intCast_zmod_of_coprime {Q : ℕ} {c : ℤ} (hcop : Nat.Coprime c.natAbs Q) :
    IsUnit (c : ZMod Q) := by
  have hnat : IsUnit ((c.natAbs : ℕ) : ZMod Q) := (ZMod.isUnit_iff_coprime c.natAbs Q).mpr hcop
  rcases Int.natAbs_eq c with hc | hc
  · rw [hc]; simpa using hnat
  · rw [hc]; simpa [Int.cast_neg] using hnat.neg

/-- Exact `φ_c(x) = c * x mod Q` equivalence for `c` coprime to `Q`. -/
def mulUnitEquiv {Q : ℕ} {c : ℤ} (hcop : Nat.Coprime c.natAbs Q) : ZMod Q ≃ ZMod Q :=
  let u : (ZMod Q)ˣ := (isUnit_intCast_zmod_of_coprime hcop).unit
  { toFun := fun x => (u : ZMod Q) * x
    invFun := fun x => ((u⁻¹ : (ZMod Q)ˣ) : ZMod Q) * x
    left_inv := fun x => by simp [← mul_assoc]
    right_inv := fun x => by simp [← mul_assoc] }

lemma mulUnitEquiv_apply {Q : ℕ} {c : ℤ} (hcop : Nat.Coprime c.natAbs Q) (x : ZMod Q) :
    mulUnitEquiv hcop x = (c : ZMod Q) * x := rfl

lemma evenEdgeRel_mul_c {Q : ℕ} [NeZero Q] (hQ : Even Q) (a c : ℤ)
    (hcop : Nat.Coprime c.natAbs Q) (x y : ZMod Q) :
    evenEdgeRel a c Q ((c : ZMod Q) * x) ((c : ZMod Q) * y) ↔ evenEdgeRel a 1 Q x y := by
  unfold evenEdgeRel
  rw [zmod_two_mul_unit_val_mod_two hQ hcop x]
  have hu : IsUnit (c : ZMod Q) := isUnit_intCast_zmod_of_coprime hcop
  have hmul : (2 : ZMod Q) * ((c : ZMod Q) * y) = (c : ZMod Q) * ((2 : ZMod Q) * y) := by ring
  rw [hmul]
  by_cases hx : x.val % 2 = 1
  · simp only [hx, ↓reduceIte, Int.cast_one]
    have hr : (a : ZMod Q) * ((c : ZMod Q) * x) + (c : ZMod Q) =
        (c : ZMod Q) * ((a : ZMod Q) * x + 1) := by ring
    rw [hr]
    exact ⟨fun h => hu.mul_left_cancel h, fun h => by rw [h]⟩
  · simp only [hx, ↓reduceIte]
    exact ⟨fun h => hu.mul_left_cancel h, fun h => by rw [h]⟩

/-- For even `Q ≥ 2` and odd `a, c`, every vertex in `modQCollatzDigraphEven a c Q` has
exact out-degree `2` (matching `base` and `base + Q / 2`). -/
theorem evenEdgeRel_out_degree_two {Q : ℕ} [NeZero Q] (hQ : Even Q) {a c : ℤ}
    (ha : Odd a) (hc : Odd c) (x : ZMod Q) :
    (Finset.univ.filter (evenEdgeRel a c Q x)).card = 2 := by
  rcases hQ with ⟨h, hh⟩
  have hh_pos : 0 < h := by
    have hQpos : 0 < Q := NeZero.pos Q
    omega
  set rhs : ZMod Q := if x.val % 2 = 1 then (a : ZMod Q) * x + (c : ZMod Q) else x
  have hrhs_even : rhs.val % 2 = 0 := by
    dsimp only [rhs]
    by_cases hx : x.val % 2 = 1
    · simp only [hx, ↓reduceIte]
      have h2dvdQ : (2 : ℤ) ∣ (Q : ℤ) := ⟨h, by omega⟩
      have heq : (((a : ZMod Q) * x + (c : ZMod Q)).val : ℤ) ≡ a * (x.val : ℤ) + c [ZMOD (Q : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]; simp
      have hm2 : (((a : ZMod Q) * x + (c : ZMod Q)).val : ℤ) ≡ a * (x.val : ℤ) + c [ZMOD 2] :=
        heq.of_dvd h2dvdQ
      rcases ha with ⟨ka, rfl⟩; rcases hc with ⟨kc, rfl⟩
      have hm : (((((2 * ka + 1 : ℤ) : ZMod Q) * x + ((2 * kc + 1 : ℤ) : ZMod Q)).val) : ℤ) % 2 =
          ((2 * ka + 1) * (x.val : ℤ) + (2 * kc + 1)) % 2 := hm2
      have hx_odd : (x.val : ℤ) % 2 = 1 := by exact_mod_cast hx
      have hsum_even : ((2 * ka + 1) * (x.val : ℤ) + (2 * kc + 1)) % 2 = 0 := by
        rw [Int.add_emod, Int.mul_emod, hx_odd]; omega
      rw [hsum_even] at hm; exact_mod_cast hm
    · simp only [hx, ↓reduceIte]; omega
  set b : ℕ := rhs.val / 2
  have hb_lt : b < h := by
    have hv : rhs.val < Q := rhs.val_lt
    omega
  have hchar : ∀ y : ZMod Q, evenEdgeRel a c Q x y ↔ y = (b : ZMod Q) ∨ y = ((b + h : ℕ) : ZMod Q) := by
    intro y
    unfold evenEdgeRel
    change (2 : ZMod Q) * y = rhs ↔ _
    have h2b : (2 * b : ℕ) = rhs.val := by omega
    have hrhs_eq : rhs = ((2 * b : ℕ) : ZMod Q) := by rw [h2b, ZMod.natCast_zmod_val]
    rw [hrhs_eq]
    have hcast_eq : (2 : ZMod Q) * y = ((2 * b : ℕ) : ZMod Q) ↔
        Q ∣ (2 * y.val + Q - 2 * b) := by
      have h2y : (2 : ZMod Q) * y = ((2 * y.val : ℕ) : ZMod Q) := by simp
      rw [h2y, ZMod.natCast_eq_natCast_iff, Nat.ModEq]
      have hv : y.val < Q := y.val_lt
      constructor
      · intro hm
        have h1 : ((2 * y.val + Q : ℕ) % Q) = (2 * b) % Q := by
          rw [Nat.add_mod_right]; exact hm
        have h2 : 2 * b < Q := by omega
        rw [Nat.mod_eq_of_lt h2] at h1
        have : (2 * y.val + Q) = 2 * b + (2 * y.val + Q - 2 * b) := by omega
        have hd : (2 * b + (2 * y.val + Q - 2 * b)) % Q = 2 * b := by rwa [← this]
        have hsub_lt : (2 * y.val + Q - 2 * b) % Q < Q := Nat.mod_lt _ (NeZero.pos Q)
        rw [Nat.add_mod, Nat.mod_eq_of_lt h2] at hd
        set r := (2 * y.val + Q - 2 * b) % Q
        have hr0 : r = 0 := by
          by_cases hlt : 2 * b + r < Q
          · rw [Nat.mod_eq_of_lt hlt] at hd; omega
          · rw [show (2 * b + r) % Q = 2 * b + r - Q by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at hd
            omega
        exact Nat.dvd_of_mod_eq_zero hr0
      · intro hdvd
        rcases hdvd with ⟨q, hq⟩
        have hsub : 2 * b ≤ 2 * y.val + Q := by omega
        have heq_add : 2 * y.val + Q = 2 * b + Q * q := by omega
        have := congrArg (· % Q) heq_add
        rw [Nat.add_mod_right, Nat.add_mul_mod_self_left] at this
        exact this
    constructor
    · intro heq
      have hdvd := hcast_eq.mp heq
      rcases hdvd with ⟨q, hq⟩
      have hv : y.val < Q := y.val_lt
      have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 := by
        have h3 : q < 3 := by by_contra hg; push Not at hg; have := Nat.mul_le_mul_left Q hg; omega
        omega
      rcases hq_cases with rfl | rfl | rfl
      · exfalso; simp only [mul_zero] at hq; omega
      · left; apply ZMod.val_injective
        rw [ZMod.val_natCast_of_lt (by omega)]; omega
      · right; apply ZMod.val_injective
        rw [ZMod.val_natCast_of_lt (by omega)]; omega
    · intro hor
      apply hcast_eq.mpr
      rcases hor with rfl | rfl
      · rw [ZMod.val_natCast_of_lt (by omega)]; exact ⟨1, by omega⟩
      · rw [ZMod.val_natCast_of_lt (by omega)]; exact ⟨2, by omega⟩
  have hne : (b : ZMod Q) ≠ ((b + h : ℕ) : ZMod Q) := by
    intro heq
    have := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
    omega
  have hset : Finset.univ.filter (evenEdgeRel a c Q x) = {(b : ZMod Q), ((b + h : ℕ) : ZMod Q)} := by
    ext y; simp [hchar y]
  rw [hset, Finset.card_pair hne]

/-- **Universal `φ_c` Mod-`Q` Digraph Isomorphism (`∀ Q ≥ 2, gcd(c, Q) = 1`):**
Maps `G_Q(a, 1)` isomorphically onto `G_Q(a, c)` via `x ↦ c * x mod Q`. -/
def phiC_modQCollatzDigraph_iso (a c : ℤ) (Q : ℕ) [NeZero Q]
    (hcop : Nat.Coprime c.natAbs Q) :
    DigraphIso (modQCollatzDigraph a 1 Q) (modQCollatzDigraph a c Q) := by
  unfold modQCollatzDigraph
  by_cases hQ : Even Q
  · rw [ite_eq_left hQ, ite_eq_left hQ]
    let f := mulUnitEquiv hcop
    refine
      { vEquiv := f
        eEquiv :=
          { toFun := fun e => ⟨(f e.1.1, f e.1.2), (evenEdgeRel_mul_c hQ a c hcop e.1.1 e.1.2).mpr e.2⟩
            invFun := fun e => ⟨(f.symm e.1.1, f.symm e.1.2), by
              apply (evenEdgeRel_mul_c hQ a c hcop (f.symm e.1.1) (f.symm e.1.2)).mp
              have h1 : (c : ZMod Q) * f.symm e.1.1 = e.1.1 := f.apply_symm_apply e.1.1
              have h2 : (c : ZMod Q) * f.symm e.1.2 = e.1.2 := f.apply_symm_apply e.1.2
              rw [h1, h2]; exact e.2⟩
            left_inv := fun e => by apply Subtype.ext; simp
            right_inv := fun e => by apply Subtype.ext; simp }
        map_tail := fun _ => rfl
        map_head := fun _ => rfl }
  · rw [ite_eq_right hQ, ite_eq_right hQ]
    let f := mulUnitEquiv hcop
    refine
      { vEquiv := f
        eEquiv := Equiv.prodCongr f (Equiv.refl (Fin 2))
        map_tail := fun _ => rfl
        map_head := fun e => by
          rcases e with ⟨x, b⟩
          change (if b = 0 then ((c : ZMod Q) * x) * (2 : ZMod Q)⁻¹
              else ((a : ZMod Q) * ((c : ZMod Q) * x) + (c : ZMod Q)) * (2 : ZMod Q)⁻¹) =
            (c : ZMod Q) * (if b = 0 then x * (2 : ZMod Q)⁻¹
              else ((a : ZMod Q) * x + ((1 : ℤ) : ZMod Q)) * (2 : ZMod Q)⁻¹)
          by_cases hb : b = 0 <;> simp only [hb, ↓reduceIte, Int.cast_one] <;> ring }

/-- Universal Hashimoto `charpoly`, Bass-Ihara reciprocal zeta determinant, and closed-walk
trace invariance under `φ_c` (`∀ Q ≥ 2, gcd(c, Q) = 1`). -/
theorem phiC_hashimoto_spectral_invariance (a c : ℤ) (Q : ℕ) [NeZero Q]
    (hcop : Nat.Coprime c.natAbs Q) :
    (hashimotoMatrix (modQCollatzDigraph a c Q)).charpoly =
      (hashimotoMatrix (modQCollatzDigraph a 1 Q)).charpoly ∧
    (1 - (Polynomial.X : ℤ[X]) • (hashimotoMatrix (modQCollatzDigraph a c Q)).map (Int.castRingHom ℤ[X])).det =
      (1 - (Polynomial.X : ℤ[X]) • (hashimotoMatrix (modQCollatzDigraph a 1 Q)).map (Int.castRingHom ℤ[X])).det ∧
    (∀ k : ℕ, Matrix.trace ((hashimotoMatrix (modQCollatzDigraph a c Q)) ^ k) =
      Matrix.trace ((hashimotoMatrix (modQCollatzDigraph a 1 Q)) ^ k)) :=
  let iso := phiC_modQCollatzDigraph_iso a c Q hcop
  ⟨(digraphIso_charpoly_eq iso).2, digraphIso_ihara_det_eq iso (Polynomial.X : ℤ[X]),
    fun k => (digraphIso_trace_pow_eq iso k).2⟩

/-! ## 3. Exact `Q = 2 ^ n` De Bruijn `dB(2, n)` Parity-Vector Conjugacy -/

/-- Integer shortcut map `T_{a, c}(x)` for odd `a, c`. -/
def intShortcut (a c x : ℤ) : ℤ :=
  if x % 2 = 1 then (a * x + c) / 2 else x / 2

/-- `k`-step MSB-first parity vector matching `_parity_vec_int` in `ihara_hashimoto_ops.py`. -/
def parityVecAux (a c : ℤ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | k + 1, x => (if x % 2 = 1 then 2 ^ k else 0) + parityVecAux a c k (intShortcut a c x)

/-- De Bruijn digraph `dB(2, n)` on `ZMod (2 ^ n)`. -/
def deBruijnEdgeRel (n : ℕ) (u v : ZMod (2 ^ n)) : Prop :=
  v = 2 * u ∨ v = 2 * u + 1

def deBruijnDigraph (n : ℕ) : FiniteDigraph where
  V := ZMod (2 ^ n)
  E := { p : ZMod (2 ^ n) × ZMod (2 ^ n) // deBruijnEdgeRel n p.1 p.2 }
  tail := fun e => e.1.1
  head := fun e => e.1.2

lemma parityVecAux_lt_two_pow (a c : ℤ) (k : ℕ) (x : ℤ) :
    parityVecAux a c k x < 2 ^ k := by
  induction k generalizing x with
  | zero => simp [parityVecAux]
  | succ m ih =>
      simp only [parityVecAux, pow_succ']
      have h := ih (intShortcut a c x)
      by_cases hx : x % 2 = 1 <;> simp [hx] <;> omega

lemma intShortcut_congr_mod_two_pow {a c : ℤ} {k : ℕ} {x y : ℤ}
    (hdvd : (2 ^ (k + 1) : ℤ) ∣ (x - y)) :
    (2 ^ k : ℤ) ∣ (intShortcut a c x - intShortcut a c y) := by
  rcases hdvd with ⟨q, hq⟩
  have h2eq : x % 2 = y % 2 := by
    have : (2 : ℤ) ∣ x - y := dvd_trans ⟨2 ^ k, by rw [pow_succ']⟩ ⟨q, hq⟩
    omega
  unfold intShortcut
  by_cases hx : x % 2 = 1
  · have hy : y % 2 = 1 := by omega
    simp only [hx, hy, ↓reduceIte]
    have hx2 : 2 * ((a * x + c) / 2) = a * x + c - (a * x + c) % 2 := by omega
    have hy2 : 2 * ((a * y + c) / 2) = a * y + c - (a * y + c) % 2 := by omega
    have hrem : (a * x + c) % 2 = (a * y + c) % 2 := by
      have hd : (2 : ℤ) ∣ (a * x + c) - (a * y + c) :=
        ⟨a * 2 ^ k * q, by
          calc (a * x + c) - (a * y + c) = a * (x - y) := by ring
            _ = a * (2 ^ (k + 1) * q) := by rw [hq]
            _ = 2 * (a * 2 ^ k * q) := by rw [pow_succ']; ring⟩
      omega
    exact ⟨a * q, by
      have hsub : 2 * ((a * x + c) / 2 - (a * y + c) / 2) = a * (x - y) := by linarith
      rw [hq, pow_succ'] at hsub; linarith⟩
  · have hy : ¬ y % 2 = 1 := by omega
    simp only [hx, hy, ↓reduceIte]
    exact ⟨q, by
      have hx2 : 2 * (x / 2) = x - x % 2 := by omega
      have hy2 : 2 * (y / 2) = y - y % 2 := by omega
      have hsub : 2 * (x / 2 - y / 2) = x - y := by linarith
      rw [hq, pow_succ'] at hsub; linarith⟩

lemma intShortcut_inj_mod_two_pow {a c : ℤ} (ha : Odd a) {k : ℕ} {x y : ℤ}
    (hpar : x % 2 = y % 2)
    (hdvd : (2 ^ k : ℤ) ∣ (intShortcut a c x - intShortcut a c y)) :
    (2 ^ (k + 1) : ℤ) ∣ (x - y) := by
  rcases hdvd with ⟨q, hq⟩
  unfold intShortcut at hq
  by_cases hx : x % 2 = 1
  · have hy : y % 2 = 1 := by omega
    simp only [hx, hy, ↓reduceIte] at hq
    have hrem : (a * x + c) % 2 = (a * y + c) % 2 := by
      rcases ha with ⟨ka, rfl⟩
      have hax : ((2 * ka + 1) * x + c) % 2 = (x + c) % 2 := by
        rw [Int.add_emod, Int.mul_emod, show (2 * ka + 1) % 2 = 1 by omega, one_mul]; omega
      have hay : ((2 * ka + 1) * y + c) % 2 = (y + c) % 2 := by
        rw [Int.add_emod, Int.mul_emod, show (2 * ka + 1) % 2 = 1 by omega, one_mul]; omega
      rw [hax, hay, Int.add_emod, Int.add_emod y, hpar]
    have hx2 : 2 * ((a * x + c) / 2) = a * x + c - (a * x + c) % 2 := by omega
    have hy2 : 2 * ((a * y + c) / 2) = a * y + c - (a * y + c) % 2 := by omega
    have hm : a * (x - y) = 2 ^ (k + 1) * q := by
      have : 2 * ((a * x + c) / 2 - (a * y + c) / 2) = a * (x - y) := by linarith
      rw [hq] at this; rw [pow_succ']; linarith
    have hcop : IsCoprime (2 ^ (k + 1) : ℤ) a := by
      refine IsCoprime.pow_left ?_
      rcases ha with ⟨ka, rfl⟩
      exact ⟨-ka, 1, by ring⟩
    exact hcop.dvd_of_dvd_mul_left ⟨q, hm⟩
  · have hy : ¬ y % 2 = 1 := by omega
    simp only [hx, hy, ↓reduceIte] at hq
    exact ⟨q, by
      have hx2 : 2 * (x / 2) = x - x % 2 := by omega
      have hy2 : 2 * (y / 2) = y - y % 2 := by omega
      have hsub : 2 * (x / 2 - y / 2) = x - y := by linarith
      rw [hq] at hsub; rw [pow_succ']; linarith⟩

lemma parityVecAux_congr_mod_two_pow {a c : ℤ} (k : ℕ) {x y : ℤ}
    (hdvd : (2 ^ k : ℤ) ∣ (x - y)) :
    parityVecAux a c k x = parityVecAux a c k y := by
  induction k generalizing x y with
  | zero => rfl
  | succ m ih =>
      simp only [parityVecAux]
      have h2 : (2 : ℤ) ∣ x - y := dvd_trans ⟨2 ^ m, by rw [pow_succ']⟩ hdvd
      have hpar : x % 2 = y % 2 := by omega
      have hstep := ih (intShortcut_congr_mod_two_pow (a := a) (c := c) hdvd)
      simp only [hpar, hstep]

lemma parityVecAux_inj_mod_two_pow {a c : ℤ} (ha : Odd a) (k : ℕ) {x y : ℤ}
    (heq : parityVecAux a c k x = parityVecAux a c k y) :
    (2 ^ k : ℤ) ∣ (x - y) := by
  induction k generalizing x y with
  | zero => simp
  | succ m ih =>
      simp only [parityVecAux] at heq
      have hx_lt := parityVecAux_lt_two_pow a c m (intShortcut a c x)
      have hy_lt := parityVecAux_lt_two_pow a c m (intShortcut a c y)
      have hpar : x % 2 = y % 2 := by
        by_cases hx : x % 2 = 1 <;> by_cases hy : y % 2 = 1 <;> simp [hx, hy] at heq ⊢ <;> omega
      have htail : parityVecAux a c m (intShortcut a c x) = parityVecAux a c m (intShortcut a c y) := by
        by_cases hx : x % 2 = 1
        · have hy : y % 2 = 1 := by omega
          simp only [hx, hy, ↓reduceIte] at heq; omega
        · have hy : ¬ y % 2 = 1 := by omega
          simp only [hx, hy, ↓reduceIte] at heq; omega
      exact intShortcut_inj_mod_two_pow ha hpar (ih htail)

lemma parityVecAux_succ_right (a c : ℤ) (k : ℕ) (x : ℤ) :
    parityVecAux a c (k + 1) x =
      2 * parityVecAux a c k x + (if (intShortcut a c)^[k] x % 2 = 1 then 1 else 0) := by
  induction k generalizing x with
  | zero =>
      simp only [parityVecAux, Function.iterate_zero_apply, pow_zero, add_zero, mul_zero, zero_add]
      by_cases hx : x % 2 = 1 <;> simp [hx]
  | succ m ih =>
      have hl : parityVecAux a c (m + 2) x =
          (if x % 2 = 1 then 2 ^ (m + 1) else 0) + parityVecAux a c (m + 1) (intShortcut a c x) := rfl
      have hr : parityVecAux a c (m + 1) x =
          (if x % 2 = 1 then 2 ^ m else 0) + parityVecAux a c m (intShortcut a c x) := rfl
      rw [hl, hr, ih (intShortcut a c x), Function.iterate_succ_apply, pow_succ']
      split_ifs <;> ring

private lemma zmod_two_pow_cast_mul_two (n : ℕ) (x : ℕ) :
    (2 : ZMod (2 ^ (n + 1))) * ((parityVecAux a c (n + 1) (x : ℤ) : ℕ) : ZMod (2 ^ (n + 1))) =
      ((2 * parityVecAux a c n (intShortcut a c (x : ℤ)) : ℕ) : ZMod (2 ^ (n + 1))) := by
  simp only [parityVecAux]
  by_cases hx : (x : ℤ) % 2 = 1
  · simp only [hx, ↓reduceIte]; push_cast
    have hkill : (2 : ZMod (2 ^ (n + 1))) * (2 ^ n : ZMod (2 ^ (n + 1))) = 0 := by
      have : (2 : ZMod (2 ^ (n + 1))) * (2 ^ n : ZMod (2 ^ (n + 1))) = ((2 ^ (n + 1) : ℕ) : ZMod (2 ^ (n + 1))) := by
        push_cast; ring
      rw [this, ZMod.natCast_self]
    calc (2 : ZMod (2 ^ (n + 1))) * ((2 ^ n : ZMod (2 ^ (n + 1))) + (parityVecAux a c n (intShortcut a c (x : ℤ)) : ZMod (2 ^ (n + 1))))
        = (2 : ZMod (2 ^ (n + 1))) * (2 ^ n : ZMod (2 ^ (n + 1))) + 2 * (parityVecAux a c n (intShortcut a c (x : ℤ)) : ZMod (2 ^ (n + 1))) := by ring
      _ = 2 * (parityVecAux a c n (intShortcut a c (x : ℤ)) : ZMod (2 ^ (n + 1))) := by rw [hkill, zero_add]
  · simp only [hx, ↓reduceIte, zero_add]; push_cast; rfl

private lemma evenEdgeRel_two_pow_iff_dvd {a c : ℤ} (ha : Odd a) (hc : Odd c)
    (n : ℕ) (x y : ZMod (2 ^ (n + 1))) :
    evenEdgeRel a c (2 ^ (n + 1)) x y ↔
      (2 ^ n : ℤ) ∣ ((y.val : ℤ) - intShortcut a c (x.val : ℤ)) := by
  unfold evenEdgeRel intShortcut
  have hrhs_even : ∀ z : ℤ, z = (if x.val % 2 = 1 then a * (x.val : ℤ) + c else (x.val : ℤ)) →
      2 * (z / 2) = z := by
    intro z hz
    by_cases hx : x.val % 2 = 1
    · rw [hz, ite_eq_left hx]
      rcases ha with ⟨ka, rfl⟩; rcases hc with ⟨kc, rfl⟩
      have hx_odd : (x.val : ℤ) % 2 = 1 := by exact_mod_cast hx
      have hev : ((2 * ka + 1) * (x.val : ℤ) + (2 * kc + 1)) % 2 = 0 := by
        rw [Int.add_emod, Int.mul_emod, hx_odd]; omega
      omega
    · rw [hz, ite_eq_right hx]; omega
  set z : ℤ := if x.val % 2 = 1 then a * (x.val : ℤ) + c else (x.val : ℤ)
  have hcast : ((2 : ZMod (2 ^ (n + 1))) * y =
      if x.val % 2 = 1 then (a : ZMod (2 ^ (n + 1))) * x + (c : ZMod (2 ^ (n + 1))) else x) ↔
      (2 ^ (n + 1) : ℤ) ∣ (2 * (y.val : ℤ) - z) := by
    have hzcast : (z : ZMod (2 ^ (n + 1))) =
        if x.val % 2 = 1 then (a : ZMod (2 ^ (n + 1))) * x + (c : ZMod (2 ^ (n + 1))) else x := by
      dsimp only [z]
      by_cases hx : x.val % 2 = 1 <;> simp [hx]
    have hycast : ((2 * (y.val : ℤ) : ℤ) : ZMod (2 ^ (n + 1))) = (2 : ZMod (2 ^ (n + 1))) * y := by
      push_cast; simp
    rw [← hzcast, ← hycast, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
    exact ⟨fun ⟨q, hq⟩ => ⟨-q, by push_cast at hq ⊢; linarith⟩,
      fun ⟨q, hq⟩ => ⟨-q, by push_cast at hq ⊢; linarith⟩⟩
  have hpar_eq : ((x.val : ℤ) % 2 = 1) ↔ (x.val % 2 = 1) := by omega
  have hdiv_eq : (if (x.val : ℤ) % 2 = 1 then (a * (x.val : ℤ) + c) / 2 else (x.val : ℤ) / 2) = z / 2 := by
    by_cases hx : x.val % 2 = 1
    · simp only [hx, hpar_eq.mpr hx, ↓reduceIte, z]
    · simp only [hx, show ¬ (x.val : ℤ) % 2 = 1 from fun h => hx (hpar_eq.mp h), ↓reduceIte, z]
  rw [hcast, hdiv_eq]
  have hz2 := hrhs_even z rfl
  have hp2 : (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n := by ring
  constructor
  · rintro ⟨q, hq⟩; exact ⟨q, by rw [hp2] at hq; linarith⟩
  · rintro ⟨q, hq⟩; exact ⟨q, by rw [hp2]; linarith⟩

/-- **Universal `Q = 2 ^ n` De Bruijn `dB(2, n)` Parity-Vector Conjugacy (`∀ n ≥ 1, Odd a, Odd c`):**
Constructs an explicit `DigraphIso` from `modQCollatzDigraph a c (2 ^ n)` onto `deBruijnDigraph n`. -/
def modTwoPow_collatz_iso_deBruijn (a c : ℤ) (ha : Odd a) (hc : Odd c) :
    ∀ (n : ℕ), 1 ≤ n → DigraphIso (modQCollatzDigraph a c (2 ^ n)) (deBruijnDigraph n)
  | 0, hn => absurd hn (by decide)
  | m + 1, _ => by
    have heven : Even (2 ^ (m + 1)) := ⟨2 ^ m, by rw [pow_succ']; ring⟩
    unfold modQCollatzDigraph
    rw [ite_eq_left heven]
    let φ_fun : ZMod (2 ^ (m + 1)) → ZMod (2 ^ (m + 1)) :=
      fun x => (parityVecAux a c (m + 1) (x.val : ℤ) : ZMod (2 ^ (m + 1)))
    have hφ_inj : Function.Injective φ_fun := by
      intro x y hxy
      have hv := congrArg ZMod.val hxy
      rw [ZMod.val_natCast_of_lt (parityVecAux_lt_two_pow a c (m + 1) _),
        ZMod.val_natCast_of_lt (parityVecAux_lt_two_pow a c (m + 1) _)] at hv
      have hdvd := parityVecAux_inj_mod_two_pow ha (m + 1) hv
      have hlt_x : x.val < 2 ^ (m + 1) := x.val_lt
      have hlt_y : y.val < 2 ^ (m + 1) := y.val_lt
      apply ZMod.val_injective
      rcases hdvd with ⟨q, hq⟩
      have hq0 : q = 0 := by nlinarith
      subst hq0; simp only [mul_zero] at hq; omega
    let φ : ZMod (2 ^ (m + 1)) ≃ ZMod (2 ^ (m + 1)) :=
      Equiv.ofBijective φ_fun (Finite.injective_iff_bijective.mp hφ_inj)
    have hrel : ∀ x y : ZMod (2 ^ (m + 1)),
        deBruijnEdgeRel (m + 1) (φ x) (φ y) ↔ evenEdgeRel a c (2 ^ (m + 1)) x y := by
      intro x y
      rw [evenEdgeRel_two_pow_iff_dvd ha hc m x y]
      change (φ y = 2 * φ x ∨ φ y = 2 * φ x + 1) ↔ _
      have h2φx : 2 * φ x = ((2 * parityVecAux a c m (intShortcut a c (x.val : ℤ)) : ℕ) : ZMod (2 ^ (m + 1))) :=
        zmod_two_pow_cast_mul_two m x.val
      have hφy_eq : φ y = ((2 * parityVecAux a c m (y.val : ℤ) +
          (if (intShortcut a c)^[m] (y.val : ℤ) % 2 = 1 then 1 else 0) : ℕ) : ZMod (2 ^ (m + 1))) := by
        change (parityVecAux a c (m + 1) (y.val : ℤ) : ZMod (2 ^ (m + 1))) = _
        rw [parityVecAux_succ_right a c m (y.val : ℤ)]
      rw [h2φx, hφy_eq]
      have hlt_y := parityVecAux_lt_two_pow a c m (y.val : ℤ)
      have hlt_x := parityVecAux_lt_two_pow a c m (intShortcut a c (x.val : ℤ))
      have hb_lt : (if (intShortcut a c)^[m] (y.val : ℤ) % 2 = 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      constructor
      · intro hor
        have hpv : parityVecAux a c m (y.val : ℤ) = parityVecAux a c m (intShortcut a c (x.val : ℤ)) := by
          rcases hor with h0 | h1
          · have hv := congrArg ZMod.val h0
            rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
          · have h1' : ((2 * parityVecAux a c m (y.val : ℤ) +
                (if (intShortcut a c)^[m] (y.val : ℤ) % 2 = 1 then 1 else 0) : ℕ) : ZMod (2 ^ (m + 1))) =
                ((2 * parityVecAux a c m (intShortcut a c (x.val : ℤ)) + 1 : ℕ) : ZMod (2 ^ (m + 1))) := by
              push_cast at h1 ⊢; exact h1
            have hv := congrArg ZMod.val h1'
            rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
        exact parityVecAux_inj_mod_two_pow ha m hpv
      · intro hdvd
        have hpv := parityVecAux_congr_mod_two_pow (a := a) (c := c) m hdvd
        rw [hpv]
        by_cases hb : (intShortcut a c)^[m] (y.val : ℤ) % 2 = 1
        · right; rw [ite_eq_left hb]; push_cast; rfl
        · left; rw [ite_eq_right hb]; push_cast; simp
    exact
      { vEquiv := φ
        eEquiv :=
          { toFun := fun e => ⟨(φ e.1.1, φ e.1.2), (hrel e.1.1 e.1.2).mpr e.2⟩
            invFun := fun e => ⟨(φ.symm e.1.1, φ.symm e.1.2), (hrel _ _).mp (by simpa using e.2)⟩
            left_inv := fun e => by apply Subtype.ext; simp
            right_inv := fun e => by apply Subtype.ext; simp }
        map_tail := fun _ => rfl
        map_head := fun _ => rfl }

/-- All odd `(a, c)` pairs produce mutually isomorphic mod-`2 ^ n` Collatz quotient digraphs
with identical Hashimoto `charpoly`, Bass-Ihara reciprocal zeta determinant, and `∀ k, Tr(H ^ k)`. -/
theorem modTwoPow_all_odd_ac_iso (a₁ c₁ a₂ c₂ : ℤ) (ha₁ : Odd a₁) (hc₁ : Odd c₁)
    (ha₂ : Odd a₂) (hc₂ : Odd c₂) (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (DigraphIso (modQCollatzDigraph a₁ c₁ (2 ^ n)) (modQCollatzDigraph a₂ c₂ (2 ^ n))) :=
  ⟨(modTwoPow_collatz_iso_deBruijn a₁ c₁ ha₁ hc₁ n hn).trans
    (modTwoPow_collatz_iso_deBruijn a₂ c₂ ha₂ hc₂ n hn).symm⟩

end

end CollatzAnalytic.ModQCollatzQuotientIsomorphismBase

/- APAF Bioinformatics | ModQCollatzQuotientIsomorphismBase.lean | Approved | 2026-12-22 -/
