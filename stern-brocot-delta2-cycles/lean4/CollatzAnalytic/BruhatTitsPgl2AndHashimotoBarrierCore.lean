/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ModQCollatzQuotientIsomorphismBase

/-!
# `GL_2(ℚ)` Conjugacy, Parabolic Commutators, & Mod-`Q` Hashimoto Barrier (`#618`, Side B)

Formalises the complete Round 12 / `DE-0316` Side-B impossibility barrier (`0` extra axioms,
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides):

1. Global `GL_2(ℚ)` diagonal conjugacy `D_c⁻¹ M_{a,c,v} D_c = M_{a,1,v}` (`c ≠ 0`) lifting to
   arbitrary finite Syracuse word products `W_{a,c}(vs)`, forcing identical `trace`, `det`,
   and `charpoly` independent of `c`.
2. Exact parabolic/unipotent commutator identity `[M_{a,c,v₁}, M_{a,c,v₂}] = [[1, u]; [0, 1]]`
   with `trace = 2`, `det = 1`, `(C - 1)² = 0`, and `C = 1 ↔ c = 0 ∨ v₁ = v₂`.
3. Universal odd-`Q ≥ 3` sharpness witness showing `gcd(c, Q) = 1` is sharp:
   `Tr(H_Q(3, Q)^2) = 4 ≠ 2 = Tr(H_Q(3, 1)^2)` and non-isomorphism of `G_Q(3, 1)` and `G_Q(3, Q)`
   (specialising to `Q = 9` / `Foil 3` `3x + 9`).
4. Principal Declaration `#618` `modq_collatz_hashimoto_isomorphism_and_pgl2_conjugacy_barrier`.

Honest scope: Side-B impossibility theorem (`collatz_conjecture_closed = False`). Does **not**
close the Collatz conjecture.
-/

namespace CollatzAnalytic.BruhatTitsPgl2AndHashimotoBarrierCore

noncomputable section

open scoped BigOperators Classical Matrix Polynomial
open CollatzAnalytic.ModQCollatzQuotientIsomorphismBase

/-! ## 1. Global `GL_2(ℚ)` Syracuse Representation & Diagonal Conjugacy -/

/-- Syracuse affine matrix `[[a, c], [0, 2^v]]` over `ℚ` matching `syracuse_pgl2_matrix`. -/
def syracusePgl2Mat (a c : ℚ) (v : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![a, c; 0, (2 : ℚ) ^ v]

/-- Inverse of `syracusePgl2Mat a c v` for `a ≠ 0`. -/
def syracusePgl2MatInv (a c : ℚ) (v : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![a⁻¹, -c / (a * (2 : ℚ) ^ v); 0, ((2 : ℚ) ^ v)⁻¹]

/-- Diagonal conjugator `D_c = diag(c, 1)`. -/
def diagC (c : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := !![c, 0; 0, 1]

/-- Inverse diagonal conjugator `D_c⁻¹ = diag(c⁻¹, 1)`. -/
def diagCInv (c : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := !![c⁻¹, 0; 0, 1]

/-- Finite Syracuse word matrix product `∏_{v ∈ vs} M_{a,c,v}`. -/
def syracuseWordMat (a c : ℚ) (vs : List ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  (vs.map (syracusePgl2Mat a c)).prod

/-- Commutator `[M_{a,c,v₁}, M_{a,c,v₂}] = M₁ M₂ M₁⁻¹ M₂⁻¹`. -/
def syracuseCommutator (a c : ℚ) (v₁ v₂ : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  syracusePgl2Mat a c v₁ * syracusePgl2Mat a c v₂ *
    syracusePgl2MatInv a c v₁ * syracusePgl2MatInv a c v₂

lemma syracusePgl2Mat_mul_inv (a c : ℚ) (v : ℕ) (ha : a ≠ 0) :
    syracusePgl2Mat a c v * syracusePgl2MatInv a c v = 1 := by
  have h2 : (2 : ℚ) ^ v ≠ 0 := pow_ne_zero v (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [syracusePgl2Mat, syracusePgl2MatInv, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp
  · field_simp; ring

lemma syracusePgl2Mat_inv_mul (a c : ℚ) (v : ℕ) (ha : a ≠ 0) :
    syracusePgl2MatInv a c v * syracusePgl2Mat a c v = 1 := by
  have h2 : (2 : ℚ) ^ v ≠ 0 := pow_ne_zero v (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [syracusePgl2Mat, syracusePgl2MatInv, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp
  · field_simp; ring

lemma diagCInv_mul_diagC (c : ℚ) (hc : c ≠ 0) : diagCInv c * diagC c = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diagC, diagCInv, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

lemma diagC_mul_diagCInv (c : ℚ) (hc : c ≠ 0) : diagC c * diagCInv c = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diagC, diagCInv, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

/-- Single-generator global `GL_2(ℚ)` conjugacy `D_c⁻¹ M_{a,c,v} D_c = M_{a,1,v}`. -/
theorem diagCInv_mul_syracusePgl2Mat_mul_diagC (a c : ℚ) (v : ℕ) (hc : c ≠ 0) :
    diagCInv c * syracusePgl2Mat a c v * diagC c = syracusePgl2Mat a 1 v := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diagC, diagCInv, syracusePgl2Mat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp

/-- Arbitrary finite-word global `GL_2(ℚ)` conjugacy `D_c⁻¹ W_{a,c}(vs) D_c = W_{a,1}(vs)`. -/
theorem diagCInv_mul_syracuseWordMat_mul_diagC (a c : ℚ) (vs : List ℕ) (hc : c ≠ 0) :
    diagCInv c * syracuseWordMat a c vs * diagC c = syracuseWordMat a 1 vs := by
  induction vs with
  | nil =>
      simp only [syracuseWordMat, List.map_nil, List.prod_nil, mul_one]
      exact diagCInv_mul_diagC c hc
  | cons v rest ih =>
      have hcons : ∀ c' : ℚ, syracuseWordMat a c' (v :: rest) =
          syracusePgl2Mat a c' v * syracuseWordMat a c' rest := fun _ => by simp [syracuseWordMat]
      rw [hcons c, hcons 1]
      have hmid : diagC c * diagCInv c = 1 := diagC_mul_diagCInv c hc
      calc diagCInv c * (syracusePgl2Mat a c v * syracuseWordMat a c rest) * diagC c
          = (diagCInv c * syracusePgl2Mat a c v * diagC c) *
              (diagCInv c * syracuseWordMat a c rest * diagC c) := by
              rw [show (diagCInv c * syracusePgl2Mat a c v * diagC c) *
                    (diagCInv c * syracuseWordMat a c rest * diagC c) =
                  diagCInv c * syracusePgl2Mat a c v * (diagC c * diagCInv c) *
                    syracuseWordMat a c rest * diagC c by simp only [mul_assoc]]
              rw [hmid, mul_one]; simp only [mul_assoc]
        _ = syracusePgl2Mat a 1 v * syracuseWordMat a 1 rest := by
              rw [diagCInv_mul_syracusePgl2Mat_mul_diagC a c v hc, ih]

/-- Upper-triangular entries of any finite Syracuse word matrix. -/
theorem syracuseWordMat_upperTri_entries (a c : ℚ) (vs : List ℕ) :
    syracuseWordMat a c vs 0 0 = a ^ vs.length ∧
    syracuseWordMat a c vs 1 0 = 0 ∧
    syracuseWordMat a c vs 1 1 = (2 : ℚ) ^ vs.sum := by
  induction vs with
  | nil => simp [syracuseWordMat]
  | cons v rest ih =>
      have hcons : syracuseWordMat a c (v :: rest) =
          syracusePgl2Mat a c v * syracuseWordMat a c rest := by simp [syracuseWordMat]
      rw [hcons, List.length_cons, List.sum_cons, pow_succ', pow_add]
      rcases ih with ⟨h00, h10, h11⟩
      refine ⟨?_, ?_, ?_⟩
      · simp [Matrix.mul_apply, Fin.sum_univ_two, syracusePgl2Mat, h00, h10]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, syracusePgl2Mat, h10]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, syracusePgl2Mat, h11]

/-- Exact `c`-independence of `trace`, `det`, and `charpoly` for every finite Syracuse word. -/
theorem syracuseWordMat_trace_det_charpoly_indep_c (a c : ℚ) (vs : List ℕ) (hc : c ≠ 0) :
    (syracuseWordMat a c vs).trace = a ^ vs.length + (2 : ℚ) ^ vs.sum ∧
    (syracuseWordMat a c vs).det = a ^ vs.length * (2 : ℚ) ^ vs.sum ∧
    (syracuseWordMat a c vs).charpoly = (syracuseWordMat a 1 vs).charpoly := by
  rcases syracuseWordMat_upperTri_entries a c vs with ⟨h00, h10, h11⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, h00, h11]
  · simp [Matrix.det_fin_two, h00, h10, h11]
  · have hcp : ∀ (M : Matrix (Fin 2) (Fin 2) ℚ),
        M.charpoly = (Polynomial.X - Polynomial.C (M 0 0)) * (Polynomial.X - Polynomial.C (M 1 1))
          - Polynomial.C (M 0 1) * Polynomial.C (M 1 0) := fun M => by
      simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
    rcases syracuseWordMat_upperTri_entries a 1 vs with ⟨k00, k10, k11⟩
    have _ := hc
    rw [hcp, hcp, h00, h10, h11, k00, k10, k11]
    simp

/-! ## 2. Strictly Parabolic / Unipotent Commutator Identity -/

/-- Closed-form commutator `[M_{a,c,v₁}, M_{a,c,v₂}] = [[1, c(2^{v₂}-2^{v₁})/2^{v₁+v₂}]; [0, 1]]`. -/
theorem syracuseCommutator_eq (a c : ℚ) (v₁ v₂ : ℕ) (ha : a ≠ 0) :
    syracuseCommutator a c v₁ v₂ =
      !![1, c * ((2 : ℚ) ^ v₂ - (2 : ℚ) ^ v₁) / ((2 : ℚ) ^ v₁ * (2 : ℚ) ^ v₂); 0, 1] := by
  have h1 : (2 : ℚ) ^ v₁ ≠ 0 := pow_ne_zero v₁ (by norm_num)
  have h2 : (2 : ℚ) ^ v₂ ≠ 0 := pow_ne_zero v₂ (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [syracuseCommutator, syracusePgl2Mat, syracusePgl2MatInv, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp
  · field_simp; ring
  · field_simp

/-- Every Syracuse commutator is strictly parabolic/unipotent: `trace = 2`, `det = 1`,
`(C - 1)² = 0`, and `C = 1 ↔ c = 0 ∨ v₁ = v₂`. -/
theorem syracuseCommutator_parabolic_unipotent (a c : ℚ) (v₁ v₂ : ℕ) (ha : a ≠ 0) :
    let C := syracuseCommutator a c v₁ v₂
    C.trace = 2 ∧ C.det = 1 ∧ (C - 1) * (C - 1) = 0 ∧ (C = 1 ↔ c = 0 ∨ v₁ = v₂) := by
  dsimp only
  rw [syracuseCommutator_eq a c v₁ v₂ ha]
  set u : ℚ := c * ((2 : ℚ) ^ v₂ - (2 : ℚ) ^ v₁) / ((2 : ℚ) ^ v₁ * (2 : ℚ) ^ v₂)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; norm_num
  · simp [Matrix.det_fin_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  · have hden : (2 : ℚ) ^ v₁ * (2 : ℚ) ^ v₂ ≠ 0 :=
      mul_ne_zero (pow_ne_zero v₁ (by norm_num)) (pow_ne_zero v₂ (by norm_num))
    constructor
    · intro h
      have h01 : u = 0 := by simpa using congrFun (congrFun h 0) 1
      have hnum : c * ((2 : ℚ) ^ v₂ - (2 : ℚ) ^ v₁) = 0 := by
        exact (div_eq_zero_iff.mp h01).resolve_right hden
      rcases mul_eq_zero.mp hnum with hc0 | hpow
      · exact Or.inl hc0
      · right
        have hpeq : (2 : ℚ) ^ v₂ = (2 : ℚ) ^ v₁ := sub_eq_zero.mp hpow
        exact (pow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num : (2 : ℚ) ≠ 1) hpeq).symm
    · intro hor
      have h01 : u = 0 := by
        rcases hor with rfl | rfl <;> simp [u]
      ext i j; fin_cases i <;> fin_cases j <;> simp [h01]

/-! ## 3. Universal Odd-`Q ≥ 3` Sharpness (`3x + Q` vs `3x + 1`, Specialising to `Q = 9`) -/

private lemma odd_two_mul_inv (Q : ℕ) [NeZero Q] (hQ : Odd Q) :
    (2 : ZMod Q) * (2 : ZMod Q)⁻¹ = 1 := by
  have hcop : Nat.Coprime 2 Q := by
    rcases hQ with ⟨k, rfl⟩
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime 2 Q).mpr hcop)

private lemma odd_collatz_self_loop_iff (a c : ℤ) (Q : ℕ) [NeZero Q] (hQ : Odd Q)
    (x : ZMod Q) (b : Fin 2) :
    (modQCollatzDigraphOdd a c Q).head (x, b) = x ↔
      (b = 0 ∧ x = 0) ∨ (b = 1 ∧ ((a : ZMod Q) - 2) * x + (c : ZMod Q) = 0) := by
  have h2u : IsUnit (2 : ZMod Q) := isUnit_iff_exists_inv.mpr ⟨(2 : ZMod Q)⁻¹, odd_two_mul_inv Q hQ⟩
  have h2mul := odd_two_mul_inv Q hQ
  have hinv_cancel : ∀ z : ZMod Q, z * (2 : ZMod Q)⁻¹ = x ↔ z = (2 : ZMod Q) * x := fun z => by
    constructor
    · intro h
      have := congrArg (fun w => (2 : ZMod Q) * w) h
      calc z = z * ((2 : ZMod Q) * (2 : ZMod Q)⁻¹) := by rw [h2mul, mul_one]
        _ = (2 : ZMod Q) * (z * (2 : ZMod Q)⁻¹) := by ring
        _ = (2 : ZMod Q) * x := this
    · intro h
      rw [h]
      calc (2 : ZMod Q) * x * (2 : ZMod Q)⁻¹ = x * ((2 : ZMod Q) * (2 : ZMod Q)⁻¹) := by ring
        _ = x := by rw [h2mul, mul_one]
  fin_cases b
  · simp only [modQCollatzDigraphOdd, Fin.zero_eta, Fin.isValue, ↓reduceIte, true_and,
      Fin.zero_ne_one, false_and, or_false, hinv_cancel]
    exact ⟨fun h => by
      have : x = 0 := by linear_combination -h
      exact this, fun h => by simp [h]⟩
  · simp only [modQCollatzDigraphOdd, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte,
      false_and, true_and, false_or, hinv_cancel]
    constructor <;> intro h <;> linear_combination h

private lemma odd_vertexAdj_diag_eq (a c : ℤ) (Q : ℕ) [NeZero Q] (x : ZMod Q) :
    vertexAdjMatrix (modQCollatzDigraphOdd a c Q) x x =
      (if (modQCollatzDigraphOdd a c Q).head (x, 0) = x then (1 : ℤ) else 0) +
      (if (modQCollatzDigraphOdd a c Q).head (x, 1) = x then (1 : ℤ) else 0) := by
  unfold vertexAdjMatrix
  rw [← Finset.sum_boole]
  trans (∑ e : ZMod Q × Fin 2,
      if e.1 = x ∧ (modQCollatzDigraphOdd a c Q).head e = x then (1 : ℤ) else 0)
  · refine Finset.sum_bij (fun e _ => e) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => h) (fun e _ => ⟨e, Finset.mem_univ _, rfl⟩) fun e _ => ?_
    have hiff : ((modQCollatzDigraphOdd a c Q).tail e = x ∧ (modQCollatzDigraphOdd a c Q).head e = x) ↔
        (e.1 = x ∧ (modQCollatzDigraphOdd a c Q).head e = x) := Iff.rfl
    simp only [hiff]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · rw [Fin.sum_univ_two]; simp
    · intro u _ hu; exact Finset.sum_eq_zero fun b _ => by simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma odd_diag_card_3_Q (Q : ℕ) [NeZero Q] (hQ : Odd Q) (x : ZMod Q) :
    vertexAdjMatrix (modQCollatzDigraphOdd 3 (Q : ℤ) Q) x x =
      if x = 0 then 2 else 0 := by
  rw [odd_vertexAdj_diag_eq, odd_collatz_self_loop_iff 3 (Q : ℤ) Q hQ x 0,
    odd_collatz_self_loop_iff 3 (Q : ℤ) Q hQ x 1]
  by_cases h0 : x = 0
  · subst h0; simp
  · have h1 : ¬ ((((3 : ℤ) : ZMod Q) - 2) * x + ((Q : ℤ) : ZMod Q) = 0) := by
      intro hx; push_cast at hx; simp only [ZMod.natCast_self, add_zero] at hx
      exact h0 (by linear_combination hx)
    simp only [true_and, Fin.zero_ne_one, false_and, or_false, one_ne_zero, h0, h1, ↓reduceIte]
    norm_num

/-- **Universal Odd-`Q ≥ 3` Sharpness (`gcd(c, Q) = 1` Required):**
For every odd `Q ≥ 3`, `3x + Q` creates a double self-loop at `0` giving `Tr(H^2) = 4`, whereas
`3x + 1` has two single self-loops (`0` and `-1`) giving `Tr(H^2) = 2`; hence they are not
isomorphic (specialising to `Q = 9` / `Foil 3` `3x + 9`). -/
theorem modQ_coprime_sharpness_odd (Q : ℕ) [NeZero Q] (hQ : Odd Q) (hQ3 : 3 ≤ Q) :
    Matrix.trace ((hashimotoMatrix (modQCollatzDigraph 3 (Q : ℤ) Q)) ^ 2) = 4 ∧
    Matrix.trace ((hashimotoMatrix (modQCollatzDigraph 3 1 Q)) ^ 2) = 2 ∧
    ¬ Nonempty (DigraphIso (modQCollatzDigraph 3 1 Q) (modQCollatzDigraph 3 (Q : ℤ) Q)) := by
  have hnotEven : ¬ Even Q := Nat.not_even_iff_odd.mpr hQ
  have htrQ : Matrix.trace ((hashimotoMatrix (modQCollatzDigraph 3 (Q : ℤ) Q)) ^ 2) = 4 := by
    unfold modQCollatzDigraph
    rw [ite_eq_right hnotEven, hashimoto_trace_sq_eq_sum_diag_sq]
    change ∑ v : ZMod Q, (vertexAdjMatrix (modQCollatzDigraphOdd 3 (Q : ℤ) Q) v v) ^ 2 = 4
    simp_rw [odd_diag_card_3_Q Q hQ]
    rw [Finset.sum_eq_single (0 : ZMod Q)]
    · norm_num
    · intro v _ hv; simp [hv]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hne01 : (0 : ZMod Q) ≠ -1 := by
    intro heq
    have h10 : (1 : ZMod Q) = 0 := by linear_combination heq
    have hQ1 : Q = 1 := ZMod.one_eq_zero_iff.mp h10
    omega
  have htr1 : Matrix.trace ((hashimotoMatrix (modQCollatzDigraph 3 1 Q)) ^ 2) = 2 := by
    unfold modQCollatzDigraph
    rw [ite_eq_right hnotEven, hashimoto_trace_sq_eq_sum_diag_sq]
    change ∑ v : ZMod Q, (vertexAdjMatrix (modQCollatzDigraphOdd 3 1 Q) v v) ^ 2 = 2
    have hdiag : ∀ v : ZMod Q, (vertexAdjMatrix (modQCollatzDigraphOdd 3 1 Q) v v) ^ 2 =
        if v = 0 then 1 else if v = -1 then 1 else 0 := fun v => by
      rw [odd_vertexAdj_diag_eq, odd_collatz_self_loop_iff 3 1 Q hQ v 0,
        odd_collatz_self_loop_iff 3 1 Q hQ v 1]
      have h1iff : ((((3 : ℤ) : ZMod Q) - 2) * v + ((1 : ℤ) : ZMod Q) = 0) ↔ v = -1 := by
        push_cast; exact ⟨fun h => by linear_combination h, fun h => by rw [h]; ring⟩
      simp only [true_and, Fin.zero_ne_one, false_and, or_false, show (1 : Fin 2) ≠ 0 by decide, false_or, h1iff]
      by_cases h0 : v = 0
      · subst h0; simp only [hne01, ↓reduceIte]; norm_num
      · by_cases hm1 : v = -1
        · subst hm1; simp only [hne01.symm, ↓reduceIte]; norm_num
        · simp only [h0, hm1, ↓reduceIte]; norm_num
    simp_rw [hdiag]
    rw [Finset.sum_eq_add (0 : ZMod Q) (-1) hne01]
    · simp [hne01.symm]
    · intro v _ hv; simp [hv.1, hv.2]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨htrQ, htr1, ?_⟩
  rintro ⟨iso⟩
  have heq := (digraphIso_trace_pow_eq iso 2).2
  omega

/-- Concrete `Q = 9` (`Foil 3`, `3x + 9` vs `3x + 1`) sharpness corollary. -/
theorem mod9_foil3_sharpness :
    Matrix.trace ((hashimotoMatrix (modQCollatzDigraph 3 9 9)) ^ 2) = 4 ∧
    Matrix.trace ((hashimotoMatrix (modQCollatzDigraph 3 1 9)) ^ 2) = 2 ∧
    ¬ Nonempty (DigraphIso (modQCollatzDigraph 3 1 9) (modQCollatzDigraph 3 9 9)) :=
  modQ_coprime_sharpness_odd 9 ⟨4, by norm_num⟩ (by decide)

/-! ## 4. Principal Declaration `#618` -/

/-- **Principal Declaration `#618` (`0` Extra Axioms, Side B):**
Universal mod-`Q` Collatz Hashimoto/Bass-Ihara isomorphism, `2^n` De Bruijn conjugacy, global
`GL_2(ℚ)` diagonal conjugacy with parabolic commutators, and odd-`Q ≥ 3` sharpness (`DE-0316`). -/
theorem modq_collatz_hashimoto_isomorphism_and_pgl2_conjugacy_barrier :
    (∀ (Q : ℕ) [NeZero Q] (a c : ℤ), Nat.Coprime c.natAbs Q →
      Nonempty (DigraphIso (modQCollatzDigraph a 1 Q) (modQCollatzDigraph a c Q)) ∧
      (hashimotoMatrix (modQCollatzDigraph a c Q)).charpoly =
        (hashimotoMatrix (modQCollatzDigraph a 1 Q)).charpoly ∧
      (1 - (Polynomial.X : ℤ[X]) • (hashimotoMatrix (modQCollatzDigraph a c Q)).map (Int.castRingHom ℤ[X])).det =
        (1 - (Polynomial.X : ℤ[X]) • (hashimotoMatrix (modQCollatzDigraph a 1 Q)).map (Int.castRingHom ℤ[X])).det ∧
      (∀ k : ℕ, Matrix.trace ((hashimotoMatrix (modQCollatzDigraph a c Q)) ^ k) =
        Matrix.trace ((hashimotoMatrix (modQCollatzDigraph a 1 Q)) ^ k))) ∧
    (∀ (n : ℕ) (a₁ c₁ a₂ c₂ : ℤ), 1 ≤ n → Odd a₁ → Odd c₁ → Odd a₂ → Odd c₂ →
      Nonempty (DigraphIso (modQCollatzDigraph a₁ c₁ (2 ^ n)) (deBruijnDigraph n)) ∧
      Nonempty (DigraphIso (modQCollatzDigraph a₁ c₁ (2 ^ n)) (modQCollatzDigraph a₂ c₂ (2 ^ n)))) ∧
    (∀ (a c : ℚ) (vs : List ℕ), c ≠ 0 →
      diagCInv c * syracuseWordMat a c vs * diagC c = syracuseWordMat a 1 vs ∧
      (syracuseWordMat a c vs).trace = a ^ vs.length + (2 : ℚ) ^ vs.sum ∧
      (syracuseWordMat a c vs).det = a ^ vs.length * (2 : ℚ) ^ vs.sum ∧
      (syracuseWordMat a c vs).charpoly = (syracuseWordMat a 1 vs).charpoly) ∧
    (∀ (a c : ℚ) (v₁ v₂ : ℕ), a ≠ 0 →
      (syracuseCommutator a c v₁ v₂).trace = 2 ∧
      (syracuseCommutator a c v₁ v₂).det = 1 ∧
      (syracuseCommutator a c v₁ v₂ - 1) * (syracuseCommutator a c v₁ v₂ - 1) = 0 ∧
      (syracuseCommutator a c v₁ v₂ = 1 ↔ c = 0 ∨ v₁ = v₂)) ∧
    (∀ (Q : ℕ) [NeZero Q], Odd Q → 3 ≤ Q →
      Matrix.trace ((hashimotoMatrix (modQCollatzDigraph 3 (Q : ℤ) Q)) ^ 2) = 4 ∧
      Matrix.trace ((hashimotoMatrix (modQCollatzDigraph 3 1 Q)) ^ 2) = 2 ∧
      ¬ Nonempty (DigraphIso (modQCollatzDigraph 3 1 Q) (modQCollatzDigraph 3 (Q : ℤ) Q))) := by
  refine ⟨fun Q _ a c hcop => ⟨⟨phiC_modQCollatzDigraph_iso a c Q hcop⟩,
      phiC_hashimoto_spectral_invariance a c Q hcop⟩,
    fun n a₁ c₁ a₂ c₂ hn ha₁ hc₁ ha₂ hc₂ =>
      ⟨⟨modTwoPow_collatz_iso_deBruijn a₁ c₁ ha₁ hc₁ n hn⟩,
        modTwoPow_all_odd_ac_iso a₁ c₁ a₂ c₂ ha₁ hc₁ ha₂ hc₂ n hn⟩,
    fun a c vs hc => ⟨diagCInv_mul_syracuseWordMat_mul_diagC a c vs hc,
      syracuseWordMat_trace_det_charpoly_indep_c a c vs hc⟩,
    fun a c v₁ v₂ ha => syracuseCommutator_parabolic_unipotent a c v₁ v₂ ha,
    fun Q _ hQ hQ3 => modQ_coprime_sharpness_odd Q hQ hQ3⟩

end

end CollatzAnalytic.BruhatTitsPgl2AndHashimotoBarrierCore

/- APAF Bioinformatics | BruhatTitsPgl2AndHashimotoBarrierCore.lean | Approved | 2026-12-22 -/
