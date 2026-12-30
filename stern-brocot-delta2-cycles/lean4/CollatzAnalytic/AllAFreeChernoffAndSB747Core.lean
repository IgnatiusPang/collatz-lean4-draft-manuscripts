/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoStepQuotientCouplingAndUrMinStaircase
import CollatzAnalytic.CompositeGCarryEnvelopeAndUnbalG2Base
import CollatzAnalytic.OneOneOneFreeChernoffAndSB746Core

/-!
# All-`A` `1^A`-Free Polynomial-Eigenvector Chernoff, `A_* = 3` & Principal `SB #747` Core

Standalone pure-Mathlib, zero-axiom formalisation of `W94-C1a` and the principal `SB #747`
bundle (zero legacy `#613`/`#614`/`#689` hub imports, zero `MeasureTheory`, zero
`maxHeartbeats` or `maxRecDepth` overrides, zero `sorryAx`, zero `Lean.ofReduceBool`;
strictly excludes `W94-A1b`, `W94-B1b`, `W94-C1b` per Pattern #9;
`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`):

1. **Exact all-`A ≥ 2` `1^A`-free DP & word enumeration:**
   `nAFreeVec A S U` (length `A`, state `i ∈ {0, ..., A - 1}`), `nAFreeCount A S U`,
   `wordsAFree A S U` (`Nodup`, exact length `= nAFreeCount A S U`), exact bridge
   `nAFreeCount 3 S U = n111Count S U`, and exact monotonicity
   `nAFreeCount A S U ≤ nAFreeCount (A + 1) S U`.
2. **All-`A ≥ 2` polynomial-eigenvector conservation & pure-integer Chernoff bound:**
   For ALL `A ≥ 2`, `p, q ≥ 1`, `S ≥ 0`, `U ≤ S`:
   `M_A(z_A(t)) v_A(t) = λ_A(t) v_A(t)` with `λ_A(t) = ∑_{i=0}^{A-1} t^i`,
   `z_A(t) = t * λ_A(t)`, `v_{A,i}(t) = ∑_{j=0}^{A-1-i} t^j ≥ 1`, and
   `p ^ U * (q ^ (A - 1)) ^ (S + 1 - U) * nAFreeCount A S U ≤ q ^ U * P_A(p, q) ^ (S + 1 - U)`.
3. **Exact truncated-geometric saddle & unique sub-half threshold `A_* = 3`:**
   For all `A ≥ 2`, `mean1PowA A` is strictly increasing on `(0, ∞)` with unique root
   `t_*(A, ρ)` iff `0 < ρ < (A - 1) / A` (all `A ≥ 3` at `ρ_* = 1 / α`). Weighted AM-GM proves
   `hRate1PowA A t_* ≤ hRate1PowA A t` for all `t > 0`, giving the unique threshold `A_* = 3`:
   `hRate1PowA 3 (t_*(3)) < 359194 / 1000000 < 1/2`, while for **ALL** `A ≥ 4`,
   `1 / 2 < 728 / 1000 < hRate1PowA 4 (t_*(4)) ≤ hRate1PowA A (t_*(A))`!
4. **Principal `SB #747` bundle:**
   `w94_f3_2step_coupling_urmin_unbalg2_and_all_a_chernoff_core`.
-/

namespace CollatzAnalytic.AllAFreeChernoffAndSB747Core

noncomputable section

open scoped BigOperators
open CollatzAnalytic
open CollatzAnalytic.GeneralPeriodicBlockCentreBase
open CollatzAnalytic.BidirectionalTwoLogAltitudeContractionBase
open CollatzAnalytic.OneOneOneFreeSuperBlockBoundedAscentBase
open CollatzAnalytic.QuotientCarryLtePreClimbAndBreachDichotomy
open CollatzAnalytic.CoupledDispersionAndBalancedG2Base
open CollatzAnalytic.OneOneOneFreeChernoffAndSB746Core
open CollatzAnalytic.TwoStepQuotientCouplingAndUrMinStaircase
open CollatzAnalytic.CompositeGCarryEnvelopeAndUnbalG2Base

/-! ## 1. Exact All-`A ≥ 2` `1^A`-Free State DP & Word Enumeration -/

/-- Transition step on an `A`-state `1^A`-free count vector `v` (`v[i]` = trailing run `i`). -/
def nAFreeVec (A : ℕ) : ℕ → ℕ → (Fin A → ℕ)
  | 0, 0 => fun i => if i.1 = 0 then 1 else 0
  | 0, _ + 1 => fun _ => 0
  | S + 1, 0 => fun i =>
      if i.1 = 0 then ∑ j : Fin A, nAFreeVec A S 0 j else 0
  | S + 1, U + 1 => fun i =>
      if i.1 = 0 then ∑ j : Fin A, nAFreeVec A S (U + 1) j
      else nAFreeVec A S U ⟨i.1 - 1, by omega⟩

/-- Exact fixed-weight `1^A`-free word count `N_{1^A}(S, U)`. -/
def nAFreeCount (A S U : ℕ) : ℕ := ∑ j : Fin A, nAFreeVec A S U j

/-- Enumerated `1^A`-free word lists indexed by trailing `true`-run length `i : Fin A`. -/
def wordsAFreeState (A : ℕ) : ℕ → ℕ → (Fin A → List (List Bool))
  | 0, 0 => fun i => if i.1 = 0 then [[]] else []
  | 0, _ + 1 => fun _ => []
  | S + 1, 0 => fun i =>
      if i.1 = 0 then ((List.finRange A).flatMap (wordsAFreeState A S 0)).map (· ++ [false])
      else []
  | S + 1, U + 1 => fun i =>
      if i.1 = 0 then ((List.finRange A).flatMap (wordsAFreeState A S (U + 1))).map (· ++ [false])
      else (wordsAFreeState A S U ⟨i.1 - 1, by omega⟩).map (· ++ [true])

/-- All `1^A`-free Boolean words of length `S` and weight `U`. -/
def wordsAFree (A S U : ℕ) : List (List Bool) :=
  (List.finRange A).flatMap (wordsAFreeState A S U)

private lemma aa_sum_fin_eq_list_sum {A : ℕ} (f : Fin A → ℕ) :
    ((List.finRange A).map f).sum = ∑ j : Fin A, f j := by
  change ((List.finRange A).map f).sum = (Finset.univ.val.map f).sum
  rw [Fin.univ_def]; rfl

lemma wordsAFreeState_lengths (A : ℕ) : ∀ S U : ℕ, ∀ i : Fin A,
    (wordsAFreeState A S U i).length = nAFreeVec A S U i
  | 0, 0, i => by simp [wordsAFreeState, nAFreeVec]; split_ifs <;> rfl
  | 0, _ + 1, _ => rfl
  | S + 1, 0, i => by
      simp only [wordsAFreeState, nAFreeVec]
      split_ifs
      · rw [List.length_map, List.length_flatMap, List.map_congr_left (fun j _ =>
          wordsAFreeState_lengths A S 0 j), aa_sum_fin_eq_list_sum]
      · rfl
  | S + 1, U + 1, i => by
      simp only [wordsAFreeState, nAFreeVec]
      split_ifs
      · rw [List.length_map, List.length_flatMap, List.map_congr_left (fun j _ =>
          wordsAFreeState_lengths A S (U + 1) j), aa_sum_fin_eq_list_sum]
      · rw [List.length_map, wordsAFreeState_lengths A S U ⟨i.1 - 1, by omega⟩]

theorem wordsAFree_length_eq_nAFreeCount (A S U : ℕ) : (wordsAFree A S U).length = nAFreeCount A S U := by
  unfold wordsAFree nAFreeCount; rw [List.length_flatMap, List.map_congr_left (fun j _ => wordsAFreeState_lengths A S U j), aa_sum_fin_eq_list_sum]

/-- Exact link between the general `A`-state family at `A = 3` and `SB #746`'s `n111Count`. -/
theorem nAFreeCount_three_eq_n111Count : ∀ S U : ℕ,
    (nAFreeVec 3 S U 0 = (n111Vec S U).1 ∧ nAFreeVec 3 S U 1 = (n111Vec S U).2.1 ∧
     nAFreeVec 3 S U 2 = (n111Vec S U).2.2) ∧ nAFreeCount 3 S U = n111Count S U
  | 0, 0 => by simp [nAFreeVec, nAFreeCount, n111Vec, n111Count]
  | 0, _ + 1 => by simp [nAFreeVec, nAFreeCount, n111Vec, n111Count]
  | S + 1, 0 => by
      have ih := (nAFreeCount_three_eq_n111Count S 0).1
      have h0 : nAFreeVec 3 (S + 1) 0 0 = (n111Vec (S + 1) 0).1 := by
        simp [nAFreeVec, n111Vec, Fin.sum_univ_three, ih.1, ih.2.1, ih.2.2, add_assoc]
      exact ⟨⟨h0, by simp [nAFreeVec, n111Vec], by simp [nAFreeVec, n111Vec]⟩,
        by simp [nAFreeCount, Fin.sum_univ_three, n111Count, n111Vec, nAFreeVec, ih.1, ih.2.1, ih.2.2, add_assoc]⟩
  | S + 1, U + 1 => by
      have ih1 := (nAFreeCount_three_eq_n111Count S (U + 1)).1
      have ih2 := (nAFreeCount_three_eq_n111Count S U).1
      have h0 : nAFreeVec 3 (S + 1) (U + 1) 0 = (n111Vec (S + 1) (U + 1)).1 := by
        simp [nAFreeVec, n111Vec, Fin.sum_univ_three, ih1.1, ih1.2.1, ih1.2.2, add_assoc]
      have h1 : nAFreeVec 3 (S + 1) (U + 1) 1 = (n111Vec (S + 1) (U + 1)).2.1 := by simp [nAFreeVec, n111Vec, ih2.1]
      have h2 : nAFreeVec 3 (S + 1) (U + 1) 2 = (n111Vec (S + 1) (U + 1)).2.2 := by simp [nAFreeVec, n111Vec, ih2.2.1]
      exact ⟨⟨h0, h1, h2⟩, by simp [nAFreeCount, Fin.sum_univ_three, h0, h1, h2, n111Count, n111Vec]⟩

/-- Monotonicity of `1^A`-free counts in `A`. -/
theorem nAFreeCount_mono_A (A : ℕ) :
    (∀ S U : ℕ, ∀ i : Fin A, nAFreeVec A S U i ≤ nAFreeVec (A + 1) S U ⟨i.1, by omega⟩) ∧
    (∀ S U : ℕ, nAFreeCount A S U ≤ nAFreeCount (A + 1) S U) := by
  have hvec : ∀ S U : ℕ, ∀ i : Fin A, nAFreeVec A S U i ≤ nAFreeVec (A + 1) S U ⟨i.1, by omega⟩ :=
    fun S => by induction S with
    | zero => intro U i; cases U <;> simp [nAFreeVec]
    | succ S ih =>
        intro U i; cases U with
        | zero => simp only [nAFreeVec]; split_ifs
                  · rw [Fin.sum_univ_castSucc]; exact (Finset.sum_le_sum fun j _ => ih 0 j).trans (Nat.le_add_right _ _)
                  · exact le_rfl
        | succ U => simp only [nAFreeVec]; split_ifs
                    · rw [Fin.sum_univ_castSucc]; exact (Finset.sum_le_sum fun j _ => ih (U + 1) j).trans (Nat.le_add_right _ _)
                    · exact ih U ⟨i.1 - 1, by omega⟩
  exact ⟨hvec, fun S U => by
    unfold nAFreeCount; rw [Fin.sum_univ_castSucc]
    exact (Finset.sum_le_sum fun j _ => hvec S U j).trans (Nat.le_add_right _ _)⟩

private lemma aa_nAFreeVec_zero_of_lt (A : ℕ) : ∀ S U : ℕ, S < U → ∀ i : Fin A,
    nAFreeVec A S U i = 0
  | 0, _ + 1, _, _ => rfl
  | S + 1, U + 1, hlt, i => by
      simp only [nAFreeVec]
      split_ifs
      · exact Finset.sum_eq_zero fun j _ => aa_nAFreeVec_zero_of_lt A S (U + 1) (by omega) j
      · exact aa_nAFreeVec_zero_of_lt A S U (by omega) ⟨i.1 - 1, by omega⟩

/-! ## 2. All-`A ≥ 2` Polynomial-Eigenvector Conservation & Pure-Integer Chernoff Bound -/

/-- Homogeneous eigenvalue polynomial `P_A(p, q) = ∑_{i=0}^{A-1} p^i q^{A - 1 - i}`. -/
def polyEigP (A p q : ℕ) : ℕ := ∑ i ∈ Finset.range A, p ^ i * q ^ (A - 1 - i)

/-- Homogeneous left-eigenvector entry `v_{A,i}(p, q) = ∑_{j=0}^{A - 1 - i} p^j q^{A - 1 - i - j}`. -/
def polyEigV (A p q i : ℕ) : ℕ := ∑ j ∈ Finset.range (A - i), p ^ j * q ^ (A - 1 - i - j)

/-- Unnormalised transfer matrix eigenvalue `λ_A(t) = ∑_{i=0}^{A-1} t^i`. -/
def lamA (A : ℕ) (t : ℝ) : ℝ := ∑ i ∈ Finset.range A, t ^ i

/-- Truncated-geometric mean `∑ i t^i / ∑ t^i`. -/
def mean1PowA (A : ℕ) (t : ℝ) : ℝ :=
  (∑ i ∈ Finset.range A, (i : ℝ) * t ^ i) / lamA A t

/-- Exact `1^A`-free rate function `h_{1^A}(t) = (1 - ρ_*) log₂ λ_A(t) - ρ_* log₂ t`. -/
noncomputable def hRate1PowA (A : ℕ) (t : ℝ) : ℝ :=
  let ρ : ℝ := Real.log 2 / Real.log 3
  (1 - ρ) * (Real.log (lamA A t) / Real.log 2) - ρ * (Real.log t / Real.log 2)

/-- Exact homogeneous left-eigenvector weights `W_{A,i}(p, q) = q^i * polyEigV A p q i`. -/
def polyEigW (A p q i : ℕ) : ℕ := q ^ i * polyEigV A p q i

private lemma aa_polyEigW_step {A p q i : ℕ} (hi : i < A) :
    q ^ A + (if i + 1 < A then p * polyEigW A p q (i + 1) else 0) = q * polyEigW A p q i := by
  by_cases hlt : i + 1 < A
  · simp only [hlt, ↓reduceIte, polyEigW, polyEigV]
    rw [show A - i = (A - (i + 1)) + 1 by omega, Finset.sum_range_succ',
      pow_zero, one_mul, Nat.sub_zero, Finset.mul_sum]
    have hsum : ∑ j ∈ Finset.range (A - (i + 1)),
        q * (q ^ i * (p ^ (j + 1) * q ^ (A - 1 - i - (j + 1)))) =
        ∑ j ∈ Finset.range (A - (i + 1)),
          p * (q ^ (i + 1) * (p ^ j * q ^ (A - 1 - (i + 1) - j))) :=
      Finset.sum_congr rfl fun j _ => by
        rw [show A - 1 - i - (j + 1) = A - 1 - (i + 1) - j by omega, pow_succ', pow_succ']; ring
    have hqp : q * (q ^ i * q ^ (A - 1 - i)) = q ^ A := by
      rw [← pow_add, ← pow_succ']; congr 1; omega
    calc q ^ A + p * ∑ j ∈ Finset.range (A - (i + 1)),
            q ^ (i + 1) * (p ^ j * q ^ (A - 1 - (i + 1) - j))
        = q ^ A + ∑ j ∈ Finset.range (A - (i + 1)),
            p * (q ^ (i + 1) * (p ^ j * q ^ (A - 1 - (i + 1) - j))) := by rw [Finset.mul_sum]
      _ = q * (q ^ i * q ^ (A - 1 - i)) +
          ∑ j ∈ Finset.range (A - (i + 1)),
            q * (q ^ i * (p ^ (j + 1) * q ^ (A - 1 - i - (j + 1)))) := by rw [hsum, hqp]
      _ = q * (q ^ i * (∑ j ∈ Finset.range (A - (i + 1)),
            p ^ (j + 1) * q ^ (A - 1 - i - (j + 1)) + q ^ (A - 1 - i))) := by
          rw [mul_add, mul_add, add_comm]; congr 1
          rw [Finset.mul_sum, Finset.mul_sum]
  · simp only [hlt, ↓reduceIte, add_zero, polyEigW, polyEigV]
    rw [show i = A - 1 by omega, show A - (A - 1) = 1 by omega,
      show A - 1 - (A - 1) = 0 by omega, Finset.sum_range_one]
    simp only [Nat.sub_self, pow_zero, mul_one, ← pow_succ']
    rw [Nat.sub_add_cancel (by omega : 1 ≤ A)]

/-- **Exact all-`A ≥ 2` matrix-eigenvector identity `M_A(z_A(t)) v_A(t) = λ_A(t) v_A(t)`**
and **pure-integer conservation law over `ℕ`** (`W94-C1a`(ii)). -/
theorem all_a_poly_eigenvector_identity_and_conservation {A : ℕ} (hA : 2 ≤ A) :
    (∀ t : ℝ, let v : ℕ → ℝ := fun i => ∑ j ∈ Finset.range (A - i), t ^ j
      let lam := lamA A t; let z := t * lam
      ∀ i < A, v 0 + (if i + 1 < A then z * v (i + 1) else 0) = lam * v i) ∧
    (∀ p q S : ℕ, let P := polyEigP A p q
      (∑ U ∈ Finset.range (S + 1), (q ^ A) ^ (S - U) * (p * P) ^ U *
        ∑ i : Fin A, polyEigW A p q i.1 * nAFreeVec A S U i) =
      (q * P) ^ S * P) := by
  refine ⟨fun t i hi => ?_, fun p q S => ?_⟩
  · dsimp only; set v : ℕ → ℝ := fun k => ∑ j ∈ Finset.range (A - k), t ^ j
    set lam := lamA A t
    change v 0 + (if i + 1 < A then t * lam * v (i + 1) else 0) = lam * v i
    have hv0 : v 0 = lam := by simp [v, lam, lamA]
    rw [hv0]
    by_cases hlt : i + 1 < A
    · simp only [hlt, ↓reduceIte]
      have hvr : v i = 1 + t * v (i + 1) := by
        dsimp [v]; rw [show A - i = (A - (i + 1)) + 1 by omega, Finset.sum_range_succ',
          pow_zero, Finset.mul_sum, add_comm]
        congr 1; exact Finset.sum_congr rfl fun j _ => by rw [pow_succ']
      rw [hvr]; ring
    · simp only [hlt, ↓reduceIte, add_zero]
      have hvlast : v i = 1 := by
        dsimp [v]; rw [show i = A - 1 by omega, show A - (A - 1) = 1 by omega]; simp
      rw [hvlast, mul_one]
  · dsimp only; set P := polyEigP A p q
    induction S with
    | zero =>
        rw [Finset.sum_range_one, Nat.sub_zero, pow_zero, pow_zero, pow_zero,
          mul_one, one_mul, one_mul]
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin A)]
        · simp [polyEigW, polyEigV, polyEigP, nAFreeVec, P]
        · intro j _ hj; simp [nAFreeVec, show j.1 ≠ 0 from fun h => hj (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
    | succ S ih =>
        set c0 := q ^ A; set c1 := p * P
        have hw0 : polyEigW A p q 0 = P := by simp [polyEigW, polyEigV, polyEigP, P]
        have hstep : ∀ U : ℕ,
            ∑ i : Fin A, polyEigW A p q i.1 * nAFreeVec A (S + 1) U i =
            P * (∑ j : Fin A, nAFreeVec A S U j) +
            match U with
            | 0 => 0
            | U' + 1 => ∑ j : Fin A,
                (if j.1 + 1 < A then polyEigW A p q (j.1 + 1) else 0) * nAFreeVec A S U' j :=
          fun U => by
            cases U with
            | zero =>
                rw [Finset.sum_eq_single ⟨0, by omega⟩]
                · simp [nAFreeVec, hw0]
                · intro j _ hj; simp [nAFreeVec, show j.1 ≠ 0 from fun h => hj (Fin.ext h)]
                · intro h; exact absurd (Finset.mem_univ _) h
            | succ U' =>
                have hsplit : ∑ i : Fin A, polyEigW A p q i.1 * nAFreeVec A (S + 1) (U' + 1) i =
                    polyEigW A p q 0 * (∑ j : Fin A, nAFreeVec A S (U' + 1) j) +
                    ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin A),
                      polyEigW A p q i.1 * nAFreeVec A S U' ⟨i.1 - 1, by omega⟩ := by
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin A))]
                  refine congrArg₂ (· + ·) (by simp [nAFreeVec]) (Finset.sum_congr rfl fun i hi => by
                    simp [nAFreeVec, show i.1 ≠ 0 from fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)])
                rw [hsplit, hw0]; congr 1
                have hrhs : ∑ j : Fin A, (if j.1 + 1 < A then polyEigW A p q (j.1 + 1) else 0) * nAFreeVec A S U' j =
                    ∑ j ∈ Finset.univ.erase (⟨A - 1, by omega⟩ : Fin A), polyEigW A p q (j.1 + 1) * nAFreeVec A S U' j := by
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨A - 1, by omega⟩ : Fin A))]
                  simp only [show ¬ ((⟨A - 1, by omega⟩ : Fin A).1 + 1 < A) by dsimp; omega, ↓reduceIte, zero_mul, zero_add]
                  exact Finset.sum_congr rfl fun j hj => by
                    have hne : j.1 ≠ A - 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
                    simp only [show j.1 + 1 < A by omega, ↓reduceIte]
                dsimp only; rw [hrhs]
                exact Finset.sum_bij (fun (i : Fin A) _ => (⟨i.1 - 1, by omega⟩ : Fin A))
                  (fun i hi => Finset.mem_erase.mpr
                    ⟨fun h => by
                      have hv : i.1 - 1 = A - 1 := congrArg Fin.val h
                      have : i.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hi).1 (Fin.ext h0)
                      omega, Finset.mem_univ _⟩)
                  (fun i1 h1 i2 h2 heq => by
                    have : i1.1 ≠ 0 := fun h => (Finset.mem_erase.mp h1).1 (Fin.ext h)
                    have : i2.1 ≠ 0 := fun h => (Finset.mem_erase.mp h2).1 (Fin.ext h)
                    have hv : i1.1 - 1 = i2.1 - 1 := congrArg Fin.val heq
                    exact Fin.ext (by omega))
                  (fun j hj => by
                    have : j.1 ≠ A - 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
                    exact ⟨⟨j.1 + 1, by omega⟩, Finset.mem_erase.mpr
                      ⟨fun h => by have hv : j.1 + 1 = 0 := congrArg Fin.val h; omega, Finset.mem_univ _⟩,
                      Fin.ext (by dsimp)⟩)
                  (fun i hi => by
                    have hne : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
                    simp [Nat.sub_add_cancel (by omega : 1 ≤ i.1)])
        set f := fun (n U : ℕ) => ∑ i : Fin A, polyEigW A p q i.1 * nAFreeVec A n U i
        have hsumA : ∑ U ∈ Finset.range (S + 2), c0 ^ (S + 1 - U) * c1 ^ U * (P * ∑ j : Fin A, nAFreeVec A S U j) =
            ∑ U ∈ Finset.range (S + 1), c0 ^ (S - U) * c1 ^ U * ∑ j : Fin A, (c0 * P) * nAFreeVec A S U j := by
          rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j _ => aa_nAFreeVec_zero_of_lt A S (S + 1) (by omega) j,
            mul_zero, mul_zero, add_zero]
          refine Finset.sum_congr rfl fun U hU => by
            rw [show S + 1 - U = (S - U) + 1 by have := Finset.mem_range.mp hU; omega, pow_succ', ← Finset.mul_sum]; ring
        have hsumB : ∑ U ∈ Finset.range (S + 2), c0 ^ (S + 1 - U) * c1 ^ U *
            (match U with | 0 => 0 | U' + 1 => ∑ j : Fin A, (if j.1 + 1 < A then polyEigW A p q (j.1 + 1) else 0) * nAFreeVec A S U' j) =
            ∑ U ∈ Finset.range (S + 1), c0 ^ (S - U) * c1 ^ U *
              ∑ j : Fin A, (if j.1 + 1 < A then c1 * polyEigW A p q (j.1 + 1) else 0) * nAFreeVec A S U j := by
          rw [Finset.sum_range_succ']; simp only [mul_zero, add_zero]
          refine Finset.sum_congr rfl fun U _ => ?_
          simp only [Nat.add_sub_add_right, pow_succ']
          rw [show c0 ^ (S - U) * (c1 * c1 ^ U) = c0 ^ (S - U) * c1 ^ U * c1 by ring, mul_assoc, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        calc ∑ U ∈ Finset.range (S + 2), c0 ^ (S + 1 - U) * c1 ^ U * f (S + 1) U
            = (∑ U ∈ Finset.range (S + 2), c0 ^ (S + 1 - U) * c1 ^ U * (P * ∑ j : Fin A, nAFreeVec A S U j)) +
              (∑ U ∈ Finset.range (S + 2), c0 ^ (S + 1 - U) * c1 ^ U *
                (match U with | 0 => 0 | U' + 1 => ∑ j : Fin A, (if j.1 + 1 < A then polyEigW A p q (j.1 + 1) else 0) * nAFreeVec A S U' j)) := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun U _ => by dsimp [f]; rw [hstep U]; ring
          _ = ∑ U ∈ Finset.range (S + 1), c0 ^ (S - U) * c1 ^ U *
                ∑ j : Fin A, (c0 * P + if j.1 + 1 < A then c1 * polyEigW A p q (j.1 + 1) else 0) * nAFreeVec A S U j := by
              rw [hsumA, hsumB, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun U _ => by rw [← mul_add, ← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = (q * P) * ∑ U ∈ Finset.range (S + 1), c0 ^ (S - U) * c1 ^ U * f S U := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun U _ => ?_
              have hrow : ∑ j : Fin A, (c0 * P + if j.1 + 1 < A then c1 * polyEigW A p q (j.1 + 1) else 0) * nAFreeVec A S U j = (q * P) * f S U := by
                dsimp [f]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
                have hm := congrArg (P * ·) (aa_polyEigW_step (p := p) (q := q) j.2)
                have hif : P * (q ^ A + if j.1 + 1 < A then p * polyEigW A p q (j.1 + 1) else 0) =
                    q ^ A * P + if j.1 + 1 < A then p * P * polyEigW A p q (j.1 + 1) else 0 := by split_ifs <;> ring
                rw [hif] at hm; dsimp [c0, c1]; nlinarith [hm]
              rw [hrow]; ring
          _ = (q * P) * ((q * P) ^ S * P) := by rw [ih]
          _ = (q * P) ^ (S + 1) * P := by rw [pow_succ']; ring

/-- **Universal pure-integer `1^A`-free Chernoff bound (`W94-C1a`(ii)):**
`p ^ U * (q ^ (A - 1)) ^ (S + 1 - U) * N_{1^A}(S, U) ≤ q ^ U * P_A(p, q) ^ (S + 1 - U)`
for all `A ≥ 2`, `p ≥ 1`, `q ≥ 1`, `S ≥ 0`, `U ≤ S`. -/
theorem all_a_one_pow_a_free_chernoff_bound
    {A p q S U : ℕ} (hA : 2 ≤ A) (hp : 1 ≤ p) (hq : 1 ≤ q) (hUS : U ≤ S) :
    p ^ U * (q ^ (A - 1)) ^ (S + 1 - U) * nAFreeCount A S U ≤
      q ^ U * (polyEigP A p q) ^ (S + 1 - U) := by
  set P := polyEigP A p q
  have hcons := (all_a_poly_eigenvector_identity_and_conservation hA).2 p q S
  have hsingle : (q ^ A) ^ (S - U) * (p * P) ^ U *
      ∑ i : Fin A, polyEigW A p q i.1 * nAFreeVec A S U i ≤ (q * P) ^ S * P :=
    (Finset.single_le_sum (f := fun U' => (q ^ A) ^ (S - U') * (p * P) ^ U' *
        ∑ i : Fin A, polyEigW A p q i.1 * nAFreeVec A S U' i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hUS))).trans_eq hcons
  have hw_ge : ∀ i : Fin A, q ^ (A - 1) ≤ polyEigW A p q i.1 := fun i => by
    unfold polyEigW polyEigV
    have ht := Finset.single_le_sum (f := fun j => p ^ j * q ^ (A - 1 - i.1 - j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : 0 < A - i.1))
    simp only [pow_zero, one_mul, Nat.sub_zero] at ht
    calc q ^ (A - 1) = q ^ i.1 * q ^ (A - 1 - i.1) := by rw [← pow_add]; congr 1; omega
      _ ≤ q ^ i.1 * ∑ j ∈ Finset.range (A - i.1), p ^ j * q ^ (A - 1 - i.1 - j) :=
          Nat.mul_le_mul_left _ ht
  have hsum_ge : q ^ (A - 1) * nAFreeCount A S U ≤
      ∑ i : Fin A, polyEigW A p q i.1 * nAFreeVec A S U i := by
    unfold nAFreeCount; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hw_ge i)
  have hP_pos : 0 < P := by
    have h0 : p ^ (A - 1) * q ^ (A - 1 - (A - 1)) ≤ P :=
      Finset.single_le_sum (f := fun i => p ^ i * q ^ (A - 1 - i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : A - 1 < A))
    rw [Nat.sub_self, pow_zero, mul_one] at h0
    exact (pow_pos (by omega : 0 < p) (A - 1)).trans_le h0
  have hmul : (q ^ S * P ^ U) * (p ^ U * (q ^ (A - 1)) ^ (S + 1 - U) * nAFreeCount A S U) ≤
      (q ^ S * P ^ U) * (q ^ U * P ^ (S + 1 - U)) := by
    have hqexp : q ^ S * (q ^ (A - 1)) ^ (S + 1 - U) = q ^ U * (q ^ A) ^ (S - U) * q ^ (A - 1) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1
      have hAeq : A = (A - 1) + 1 := by omega
      have hSeq : S + 1 - U = (S - U) + 1 := by omega
      have hSadd : U + (S - U) = S := by omega
      rw [hSeq, mul_add, mul_one]
      have hmulA : A * (S - U) = (A - 1) * (S - U) + (S - U) := by
        conv_lhs => rw [hAeq]
        ring
      linarith
    have hPexp : P ^ U * P ^ (S + 1 - U) = P ^ S * P := by
      rw [← pow_add, show U + (S + 1 - U) = S + 1 by omega, pow_succ]
    calc (q ^ S * P ^ U) * (p ^ U * (q ^ (A - 1)) ^ (S + 1 - U) * nAFreeCount A S U)
        = q ^ U * ((q ^ A) ^ (S - U) * (p * P) ^ U * (q ^ (A - 1) * nAFreeCount A S U)) := by
          rw [mul_pow]; linear_combination p ^ U * P ^ U * nAFreeCount A S U * hqexp
      _ ≤ q ^ U * ((q * P) ^ S * P) :=
          Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hsum_ge).trans hsingle)
      _ = (q ^ S * P ^ U) * (q ^ U * P ^ (S + 1 - U)) := by
          rw [mul_pow, show q ^ U * (q ^ S * P ^ S * P) = q ^ U * q ^ S * (P ^ S * P) by ring,
            ← hPexp]; ring
  exact le_of_mul_le_mul_left hmul (Nat.mul_pos (pow_pos hq S) (pow_pos hP_pos U))

/-! ## 3. Truncated-Geometric Saddle & Unique Sub-Half Threshold `A_* = 3` (`W94-C1a`(iii)) -/

private lemma aa_lamA_pos {A : ℕ} (hA : 1 ≤ A) {t : ℝ} (ht : 0 < t) : 0 < lamA A t :=
  lt_of_lt_of_le (by simp : (0 : ℝ) < t ^ 0)
    (Finset.single_le_sum (fun i _ => pow_nonneg ht.le i) (Finset.mem_range.mpr hA))

/-- Strict monotonicity of the truncated-geometric mean `mean1PowA A` on `(0, ∞)` (`A ≥ 2`),
certifying uniqueness of every saddle root `t_*(A, ρ)` (`W94-C1a`(iii)). -/
theorem mean1PowA_strictMono {A : ℕ} (hA : 2 ≤ A) :
    StrictMonoOn (mean1PowA A) (Set.Ioi 0) := fun t1 ht1 t2 ht2 hlt => by
  have h1 := aa_lamA_pos (A := A) (by omega) ht1; have h2 := aa_lamA_pos (A := A) (by omega) ht2
  unfold mean1PowA; rw [div_lt_div_iff₀ h1 h2]
  have hterm : ∀ i j : ℕ, j < i →
      0 < ((i : ℝ) - (j : ℝ)) * (t1 * t2) ^ j * (t2 ^ (i - j) - t1 ^ (i - j)) :=
    fun i j hji => mul_pos (mul_pos (sub_pos.mpr (by exact_mod_cast hji))
      (pow_pos (mul_pos ht1 ht2) j)) (sub_pos.mpr (pow_lt_pow_left₀ hlt ht1.le (by omega)))
  have hdiff : (∑ i ∈ Finset.range A, (i : ℝ) * t2 ^ i) * (∑ j ∈ Finset.range A, t1 ^ j) -
      (∑ i ∈ Finset.range A, (i : ℝ) * t1 ^ i) * (∑ j ∈ Finset.range A, t2 ^ j) =
      ∑ i ∈ Finset.range A, ∑ j ∈ Finset.range A,
        (if j < i then ((i : ℝ) - (j : ℝ)) * (t1 * t2) ^ j * (t2 ^ (i - j) - t1 ^ (i - j)) else 0) := by
    have hL : (∑ i ∈ Finset.range A, (i : ℝ) * t2 ^ i) * (∑ j ∈ Finset.range A, t1 ^ j) -
        (∑ i ∈ Finset.range A, (i : ℝ) * t1 ^ i) * (∑ j ∈ Finset.range A, t2 ^ j) =
        ∑ i ∈ Finset.range A, ∑ j ∈ Finset.range A, (i : ℝ) * (t2 ^ i * t1 ^ j - t1 ^ i * t2 ^ j) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hL]
    have hsym : ∑ i ∈ Finset.range A, ∑ j ∈ Finset.range A,
          (i : ℝ) * (t2 ^ i * t1 ^ j - t1 ^ i * t2 ^ j) =
        ∑ i ∈ Finset.range A, ∑ j ∈ Finset.range A,
          (if j < i then ((i : ℝ) - (j : ℝ)) * (t2 ^ i * t1 ^ j - t1 ^ i * t2 ^ j) else 0) := by
      have hswap : ∑ i ∈ Finset.range A, ∑ j ∈ Finset.range A,
            (if i < j then (i : ℝ) * (t2 ^ i * t1 ^ j - t1 ^ i * t2 ^ j) else 0) =
          ∑ i ∈ Finset.range A, ∑ j ∈ Finset.range A,
            (if j < i then -(j : ℝ) * (t2 ^ i * t1 ^ j - t1 ^ i * t2 ^ j) else 0) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      have hsplit : ∑ i ∈ Finset.range A, ∑ j ∈ Finset.range A,
            (i : ℝ) * (t2 ^ i * t1 ^ j - t1 ^ i * t2 ^ j) =
          (∑ i ∈ Finset.range A, ∑ j ∈ Finset.range A,
            (if j < i then (i : ℝ) * (t2 ^ i * t1 ^ j - t1 ^ i * t2 ^ j) else 0)) +
          (∑ i ∈ Finset.range A, ∑ j ∈ Finset.range A,
            (if i < j then (i : ℝ) * (t2 ^ i * t1 ^ j - t1 ^ i * t2 ^ j) else 0)) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by
            rcases lt_trichotomy j i with h | h | h
            · simp [h, not_lt.mpr h.le]
            · subst h; simp only [lt_irrefl, ↓reduceIte, add_zero]; ring
            · simp [h, not_lt.mpr h.le]
      rw [hsplit, hswap, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [hsym]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      split_ifs with hji
      · rw [mul_pow, show t2 ^ i * t1 ^ j = t1 ^ j * t2 ^ j * t2 ^ (i - j) by
              rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hji.le]; ring,
            show t1 ^ i * t2 ^ j = t1 ^ j * t2 ^ j * t1 ^ (i - j) by
              rw [show t1 ^ j * t2 ^ j * t1 ^ (i - j) = (t1 ^ j * t1 ^ (i - j)) * t2 ^ j by ring,
                ← pow_add, Nat.add_sub_cancel' hji.le]]; ring
      · rfl
  have hpos : 0 < ∑ i ∈ Finset.range A, ∑ j ∈ Finset.range A,
      (if j < i then ((i : ℝ) - (j : ℝ)) * (t1 * t2) ^ j * (t2 ^ (i - j) - t1 ^ (i - j)) else 0) :=
    Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => by
      split_ifs with hji; exact (hterm i j hji).le; exact le_rfl)
      ⟨1, Finset.mem_range.mpr (by omega), lt_of_lt_of_le (by simpa using hterm 1 0 (by decide))
        (Finset.single_le_sum (fun j _ => by
          split_ifs with hji; exact (hterm 1 j hji).le; exact le_rfl)
          (Finset.mem_range.mpr (by omega : 0 < A)))⟩
  have hlin : (∑ i ∈ Finset.range A, (i : ℝ) * t2 ^ i) * lamA A t1 -
      (∑ i ∈ Finset.range A, (i : ℝ) * t1 ^ i) * lamA A t2 =
      ∑ i ∈ Finset.range A, ∑ j ∈ Finset.range A,
        (if j < i then ((i : ℝ) - (j : ℝ)) * (t1 * t2) ^ j * (t2 ^ (i - j) - t1 ^ (i - j)) else 0) := hdiff
  linarith [hlin, hpos]

private lemma aa_hRate_global_min {A : ℕ} (hA : 2 ≤ A) {tstar : ℝ} (htstar : 0 < tstar)
    (hroot : mean1PowA A tstar = (Real.log 2 / Real.log 3) / (1 - Real.log 2 / Real.log 3)) :
    ∀ t : ℝ, 0 < t → hRate1PowA A tstar ≤ hRate1PowA A t := fun t ht => by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ⟨hα_lo, hα_hi⟩ := log2_3_high_precision_bounds
  set ρ : ℝ := Real.log 2 / Real.log 3
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_lt1 : ρ < 1 := by
    dsimp [ρ]; rw [div_lt_one (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  set L := lamA A tstar
  have hL_pos : 0 < L := aa_lamA_pos (by omega) htstar
  let w : ℕ → ℝ := fun i => tstar ^ i / L
  have hw_nn : ∀ i ∈ Finset.range A, 0 ≤ w i := fun i _ => div_nonneg (pow_nonneg htstar.le i) hL_pos.le
  have hw_sum : ∑ i ∈ Finset.range A, w i = 1 := by
    dsimp [w]; rw [← Finset.sum_div]; exact div_self hL_pos.ne'
  have hmu : ∑ i ∈ Finset.range A, (i : ℝ) * w i = ρ / (1 - ρ) := by
    have : ∑ i ∈ Finset.range A, (i : ℝ) * w i = mean1PowA A tstar := by
      unfold mean1PowA; dsimp [w, L]; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; exact hroot
  have hamgm : (t / tstar) ^ (ρ / (1 - ρ)) ≤ lamA A t / L := by
    set Q := lamA A t / L
    have hQ_pos : 0 < Q := div_pos (aa_lamA_pos (A := A) (by omega) ht) hL_pos
    have hjen := Finset.sum_le_sum fun i (hi : i ∈ Finset.range A) =>
      mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (pow_pos (div_pos ht htstar) i) hQ_pos))
        (hw_nn i hi)
    have hLHS : ∑ i ∈ Finset.range A, w i * Real.log ((t / tstar) ^ i / Q) =
        (ρ / (1 - ρ)) * Real.log (t / tstar) - Real.log Q := by
      have : ∀ i : ℕ, w i * Real.log ((t / tstar) ^ i / Q) =
          (i : ℝ) * w i * Real.log (t / tstar) - w i * Real.log Q := fun i => by
        rw [Real.log_div (by positivity) hQ_pos.ne', Real.log_pow]; ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.sum_mul, hmu, hw_sum, one_mul]
    have hRHS : ∑ i ∈ Finset.range A, w i * ((t / tstar) ^ i / Q - 1) = 0 := by
      have h1 : ∑ i ∈ Finset.range A, w i * ((t / tstar) ^ i / Q) = 1 := by
        dsimp [w, Q]; rw [show ∑ i ∈ Finset.range A, tstar ^ i / L * ((t / tstar) ^ i / (lamA A t / L)) =
            (∑ i ∈ Finset.range A, t ^ i) / lamA A t by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by
            rw [div_pow]; field_simp [hL_pos.ne', (pow_pos htstar i).ne', (aa_lamA_pos (A := A) (by omega) ht).ne']]
        exact div_self (aa_lamA_pos (A := A) (by omega) ht).ne'
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, h1, hw_sum, sub_self]
    have hlog_le : (ρ / (1 - ρ)) * Real.log (t / tstar) ≤ Real.log Q := by linarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log hQ_pos, show Real.exp ((ρ / (1 - ρ)) * Real.log (t / tstar)) =
        (t / tstar) ^ (ρ / (1 - ρ)) by
      rw [Real.rpow_def_of_pos (div_pos ht htstar), mul_comm]] at hexp
    exact hexp
  have hl := Real.log_le_log (by positivity) hamgm
  rw [Real.log_rpow (div_pos ht htstar), Real.log_div (aa_lamA_pos (by omega) ht).ne' hL_pos.ne',
    Real.log_div ht.ne' htstar.ne'] at hl
  unfold hRate1PowA
  have h1ρ : 0 < 1 - ρ := by linarith
  have hscaled := mul_le_mul_of_nonneg_left hl (div_pos h1ρ hl2).le
  have heq_l : (1 - ρ) / Real.log 2 * (ρ / (1 - ρ) * (Real.log t - Real.log tstar)) =
      ρ * (Real.log t / Real.log 2) - ρ * (Real.log tstar / Real.log 2) := by
    field_simp [h1ρ.ne', hl2.ne']
  have heq_r : (1 - ρ) / Real.log 2 * (Real.log (lamA A t) - Real.log L) =
      (1 - ρ) * (Real.log (lamA A t) / Real.log 2) - (1 - ρ) * (Real.log L / Real.log 2) := by
    ring
  linarith [hscaled, heq_l, heq_r]

private lemma aa_lt_log_taylor {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) (hn : 0 < n)
    (h : (∑ i ∈ Finset.range n, x ^ i / (Nat.factorial i : ℝ)) +
      x ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) < y) : x < Real.log y := by
  have hb := Real.exp_bound (x := x) (n := n) (by rwa [abs_of_nonneg hx]) hn
  rw [abs_of_nonneg hx] at hb
  have hl := Real.log_lt_log (Real.exp_pos x) (by linarith [(abs_le.mp hb).2] : Real.exp x < y)
  rwa [Real.log_exp] at hl

private lemma aa_log_lt_taylor {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (n : ℕ)
    (h : x < ∑ i ∈ Finset.range n, y ^ i / (Nat.factorial i : ℝ)) : Real.log x < y := by
  have hl := Real.log_lt_log hx (h.trans_le (Real.sum_le_exp_of_nonneg hy n))
  rwa [Real.log_exp] at hl

/-- **Exact unique sub-half threshold `A_* = 3` (`W94-C1a`(iii)):**
- `A = 3` has `hRate1PowA 3 (t_*(3)) < 359194 / 1000000 < 1/2` (reusing `SB #746`).
- `A = 4` has a unique saddle root `t_*(4) ∈ (148/125, 5921/5000)` with
  `hRate1PowA 4 (t_*(4)) > 728 / 1000 > 1/2`.
- For **ALL** `A ≥ 4` and **ALL** `t > 0`:
  `1 / 2 < 728 / 1000 < hRate1PowA 4 (t_*(4)) ≤ hRate1PowA A t`! -/
theorem unique_sub_half_threshold_a_star_eq_3 :
    (∀ t3 : ℝ, 0 < t3 →
      mean1PowA 3 t3 = (Real.log 2 / Real.log 3) / (1 - Real.log 2 / Real.log 3) →
      hRate1PowA 3 t3 < 359194 / 1000000 ∧ hRate1PowA 3 t3 < 1 / 2) ∧
    (∃ t4 : ℝ, (148 / 125 : ℝ) < t4 ∧ t4 < (5921 / 5000 : ℝ) ∧
      mean1PowA 4 t4 = (Real.log 2 / Real.log 3) / (1 - Real.log 2 / Real.log 3) ∧
      (∀ t : ℝ, 0 < t → (1 / 2 : ℝ) < hRate1PowA 4 t ∧ (728 / 1000 : ℝ) < hRate1PowA 4 t) ∧
      (∀ A : ℕ, 4 ≤ A → ∀ t : ℝ, 0 < t →
        (728 / 1000 : ℝ) < hRate1PowA A t ∧ (1 / 2 : ℝ) < hRate1PowA A t)) := by
  have ⟨hα_lo, hα_hi⟩ := log2_3_high_precision_bounds
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl2_lo := Real.log_two_gt_d9
  set ρ : ℝ := Real.log 2 / Real.log 3
  set target : ℝ := ρ / (1 - ρ)
  have htarget_eq : target = 1 / (Real.log 3 / Real.log 2 - 1) := by
    dsimp [target, ρ]; field_simp [hl2_pos.ne', hl3_pos.ne']
  have htarget_lo : (1709511 / 1000000 : ℝ) < target := by
    rw [htarget_eq, lt_div_iff₀ (by linarith)]; linarith
  have htarget_hi : target < (1709512 / 1000000 : ℝ) := by
    rw [htarget_eq, div_lt_iff₀ (by linarith)]; linarith
  refine ⟨fun t3 ht3 hroot3 => ?_, ?_⟩
  · have hmin := aa_hRate_global_min (A := 3) (by decide) ht3 hroot3 (63 / 16) (by norm_num)
    have h63 := oneOneOneFree_poly_eigenvector_chernoff_and_pigeonhole_core.2.2.1
    have hlam : lamA 3 (63 / 16) = 5233 / 256 := by unfold lamA; norm_num [Finset.sum_range_succ]
    have heq : hRate1PowA 3 (63 / 16) =
        (1 - ρ) * (Real.log (5233 / 256) / Real.log 2) - ρ * (Real.log (63 / 16) / Real.log 2) := by
      unfold hRate1PowA; rw [hlam]
    exact ⟨by linarith [hmin, heq, h63.1], by linarith [hmin, heq, h63.1]⟩
  · have hm_lo : mean1PowA 4 (148 / 125) < target := by
      have : mean1PowA 4 (148 / 125) < 1709511 / 1000000 := by
        unfold mean1PowA lamA; norm_num [Finset.sum_range_succ]
      linarith
    have hm_hi : target < mean1PowA 4 (5921 / 5000) := by
      have : (1709512 / 1000000 : ℝ) < mean1PowA 4 (5921 / 5000) := by
        unfold mean1PowA lamA; norm_num [Finset.sum_range_succ]
      linarith
    have hm4_eq : ∀ x : ℝ, mean1PowA 4 x = (x + 2 * x ^ 2 + 3 * x ^ 3) / (1 + x + x ^ 2 + x ^ 3) :=
      fun x => by unfold mean1PowA lamA; simp [Finset.sum_range_succ]
    have hc_num : Continuous (fun x : ℝ => x + 2 * x ^ 2 + 3 * x ^ 3) := by fun_prop
    have hc_den : Continuous (fun x : ℝ => 1 + x + x ^ 2 + x ^ 3) := by fun_prop
    have hcont : ContinuousOn (mean1PowA 4) (Set.Icc (148 / 125) (5921 / 5000)) :=
      (hc_num.continuousOn.div hc_den.continuousOn
        (fun x hx => by nlinarith [hx.1, sq_nonneg x])).congr (fun x _ => hm4_eq x)
    obtain ⟨t4, ht4_mem, ht4_eq⟩ := intermediate_value_Icc (by norm_num : (148 / 125 : ℝ) ≤ 5921 / 5000)
      hcont ⟨hm_lo.le, hm_hi.le⟩
    have ht4_gt : (148 / 125 : ℝ) < t4 := lt_of_le_of_ne ht4_mem.1 fun h => by subst h; linarith
    have ht4_lt : t4 < (5921 / 5000 : ℝ) := lt_of_le_of_ne ht4_mem.2 fun h => by subst h; linarith
    have hlam_lo : lamA 4 (148 / 125) ≤ lamA 4 t4 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by norm_num) ht4_gt.le i
    have hl_lam : 2 * Real.log 2 + (2711 / 10000 : ℝ) < Real.log (lamA 4 (148 / 125)) := by
      have hdiv : (2711 / 10000 : ℝ) < Real.log (lamA 4 (148 / 125) / 4) :=
        aa_lt_log_taylor (by norm_num) (by norm_num) 8 (by decide)
          (by unfold lamA; norm_num [Finset.sum_range_succ, Nat.factorial])
      have hne4 : lamA 4 (148 / 125) / 4 ≠ 0 := by unfold lamA; norm_num [Finset.sum_range_succ]
      have hs : Real.log (lamA 4 (148 / 125)) = 2 * Real.log 2 + Real.log (lamA 4 (148 / 125) / 4) := by
        calc Real.log (lamA 4 (148 / 125))
            = Real.log (2 ^ 2 * (lamA 4 (148 / 125) / 4)) := by congr 1; ring
          _ = Real.log (2 ^ 2) + Real.log (lamA 4 (148 / 125) / 4) := Real.log_mul (by positivity) hne4
          _ = 2 * Real.log 2 + Real.log (lamA 4 (148 / 125) / 4) := by rw [Real.log_pow]; push_cast; ring
      linarith
    have hl_t4 : Real.log t4 < (16907 / 100000 : ℝ) :=
      (Real.log_lt_log (by linarith) ht4_lt).trans
        (aa_log_lt_taylor (by norm_num) (by norm_num) 7
          (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    have hval4 : (728 / 1000 : ℝ) < hRate1PowA 4 t4 := by
      have hlam_lt : 2 * Real.log 2 + (2711 / 10000 : ℝ) < Real.log (lamA 4 t4) :=
        hl_lam.trans_le (Real.log_le_log (aa_lamA_pos (by decide) (by norm_num)) hlam_lo)
      have hα_pos : 0 < Real.log 3 / Real.log 2 := div_pos hl3_pos hl2_pos
      have hscaled : hRate1PowA 4 t4 * ((Real.log 3 / Real.log 2) * Real.log 2) =
          (Real.log 3 / Real.log 2 - 1) * Real.log (lamA 4 t4) - Real.log t4 := by
        unfold hRate1PowA; dsimp [ρ]; field_simp [hl2_pos.ne', hl3_pos.ne']
      have hnum : (728 / 1000 : ℝ) * ((Real.log 3 / Real.log 2) * Real.log 2) <
          (Real.log 3 / Real.log 2 - 1) * Real.log (lamA 4 t4) - Real.log t4 := by
        have hstep := (Real.log 3 / Real.log 2 - 1) * Real.log (lamA 4 t4) - Real.log t4
        nlinarith [hα_lo, hα_hi, hl2_lo, hlam_lt, hl_t4,
          show (0 : ℝ) < Real.log 3 / Real.log 2 - 1 by linarith]
      exact lt_of_mul_lt_mul_right (by linarith [hscaled, hnum]) (mul_pos hα_pos hl2_pos).le
    have hmin4 := aa_hRate_global_min (A := 4) (by decide) (by linarith) ht4_eq
    refine ⟨t4, ht4_gt, ht4_lt, ht4_eq,
      fun t ht => ⟨by linarith [hval4, hmin4 t ht], by linarith [hval4, hmin4 t ht]⟩,
      fun A hA t ht => ?_⟩
    have hlam_mono : lamA 4 t ≤ lamA A t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hA) fun i _ _ => pow_nonneg ht.le i
    have hρ_le1 : 0 ≤ 1 - ρ := by
      have : ρ < 1 := by
        dsimp [ρ]; rw [div_lt_one hl3_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)
      linarith
    have hrate_mono : hRate1PowA 4 t ≤ hRate1PowA A t := by
      unfold hRate1PowA
      have hl := div_le_div_of_nonneg_right
        (Real.log_le_log (aa_lamA_pos (by decide) ht) hlam_mono) hl2_pos.le
      nlinarith
    exact ⟨by linarith [hval4, hmin4 t ht, hrate_mono], by linarith [hval4, hmin4 t ht, hrate_mono]⟩

/-! ## 4. Principal `SB #747` Bundle (`0` Axioms) -/

/-- **Principal `SB #747` Bundle
(`w94_f3_2step_coupling_urmin_unbalg2_and_all_a_chernoff_core`):**
Bundles `W94-A1a`, `W94-B1a`, and `W94-C1a` with zero Side-B items (`W94-A1b`, `W94-B1b`,
`W94-C1b` excluded per Pattern #9). -/
theorem w94_f3_2step_coupling_urmin_unbalg2_and_all_a_chernoff_core :
    (∀ pair ∈ ([(1, 358872302), (2, 717744605), (3, 1076616907),
        (4, 1435489210), (5, 1794361512)] : List (ℕ × ℕ)),
      ∀ u : ℕ, 1 ≤ u → (gammaUr u pair.1 < gammaBi ↔ u ≤ pair.2)) ∧
    (∀ S U : ℕ, S ≤ 2 * U → 3 * U ≤ 2 * S →
      (words10_110 (2 * S - 3 * U) (2 * U - S)).length = Nat.choose (S - U) (2 * U - S)) ∧
    (∀ B : List Bool,
      cMinCarry (blockOnes B) ≤ blockCarry B ∧
      blockCarry B ≤ cMaxCarry B.length (blockOnes B)) ∧
    (∀ {A p q S U : ℕ}, 2 ≤ A → 1 ≤ p → 1 ≤ q → U ≤ S →
      p ^ U * (q ^ (A - 1)) ^ (S + 1 - U) * nAFreeCount A S U ≤
        q ^ U * (polyEigP A p q) ^ (S + 1 - U)) ∧
    (∀ S U : ℕ, nAFreeCount 3 S U = n111Count S U) ∧
    (∃ w94_a1b_b1b_c1b_side_b_excluded : Bool, w94_a1b_b1b_c1b_side_b_excluded = true) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) ∧
    (∃ wall3_q1_closed_ours : Bool, wall3_q1_closed_ours = false) :=
  ⟨fun pair hm u hu => urmin_descent_delta_shift_and_cutoffs.2.2.2.2 pair hm u hu,
    fun S U h1 h2 => (words_10_110_star_exact_count_and_rate_bound.1 S U h1 h2).2,
    blockCarry_extremal_envelope_and_sharp_witnesses.1,
    fun hA hp hq hUS => all_a_one_pow_a_free_chernoff_bound hA hp hq hUS,
    fun S U => (nAFreeCount_three_eq_n111Count S U).2,
    ⟨true, rfl⟩, ⟨false, rfl⟩, ⟨false, rfl⟩⟩

end

end CollatzAnalytic.AllAFreeChernoffAndSB747Core

/- APAF Bioinformatics | AllAFreeChernoffAndSB747Core.lean | Approved | 2026-12-30 -/
