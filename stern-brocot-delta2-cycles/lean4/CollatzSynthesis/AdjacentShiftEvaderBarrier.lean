/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzSynthesis.AsyncSmoothDetEvaderBarrier

/-!
# Barrier `FI-005` & Survivor `I1-b`: Adjacent-Shift Lower Bound & Ternary Lattice Witness on `wEvader65`

Complements the `invariant-discovery-lab` Failed-Invariant Registry (`FI-005` vs Family `I1-b`):

1. **Side B Universal Rotation Barrier (`adjacent_shift_diff_evader65_barrier`):**
   Refutes the adjacent 1-shift sub-modulus class `|Q_{j+1} - Q_j| < c * D` (`c <= 10.82`)
   on `wEvader65` (`S = 65, A = 41, N = 17, 2^27 < D, D ∤ drift`): for **every** block-boundary
   index `j < 17`,
   `1082 * cycleDen wEvader65 < 100 * adjShiftDiffU sEvader65 j`,
   where `adjShiftDiffU s j = |(asyncSelPoly block5Base tail3 (rotateWordLeft (j + 1) s) : ℤ) -
     (asyncSelPoly block5Base tail3 (rotateWordLeft j s) : ℤ)|`.
2. **Side A Survivor Witness (`ternary_lattice_short_vector_evader65_witness`):**
   Demonstrates that Family `I1-b` ternary subset-sum lattice combinations
   `c ∈ {-1, 0, 1}^17` strictly break through the `FI-005` wall on the exact same evader
   `wEvader65`, achieving:
   `0 < |∑ j : Fin 17, evader65TernaryCoeff j * (asyncSelPoly block5Base tail3 (rotateWordLeft j sEvader65) : ℤ)|`
   and `360000 * |...| < (cycleDen wEvader65 : ℤ)` (`ratio ≈ 2.7777e-6 < 1 / 360000`).
-/

namespace CollatzSynthesis.AdjacentShiftEvaderBarrier

open CollatzLean
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.SynchronousBlockSubshiftClosure
open CollatzAnalytic.AsyncSmoothDetFloor
open CollatzSynthesis.AsyncSmoothDetEvaderBarrier

/-! ## 1. Fast Pure-Kernel Selector Evaluator & Adjacent Shift Definition -/

/-- Exact asynchronous block-boundary quotient `Q_j = asyncSelPoly block5Base tail3 (rotateWordLeft j s)`. -/
def blkSelQ (s : List Bool) (j : ℕ) : ℕ :=
  asyncSelPoly block5Base tail3 (rotateWordLeft j s)

/-- Adjacent 1-shift absolute difference `|Q_{j+1} - Q_j|` along cyclic block rotations of `s`. -/
def adjShiftDiffU (s : List Bool) (j : ℕ) : ℕ :=
  Int.natAbs ((blkSelQ s (j + 1) : ℤ) - (blkSelQ s j : ℤ))

/-- Fast reflected evaluator for `blkSelQ` using `fastOnesDrift`. -/
private def fastBlkSelQ (s : List Bool) (j : ℕ) : ℕ :=
  let w := asyncBlocksWord block5Base tail3 s
  let D := 2 ^ w.length - 3 ^ (fastOnesDrift w).1
  let wj := asyncBlocksWord block5Base tail3 (rotateWordLeft j s)
  (5 * (fastOnesDrift wj).2 - 23 * D) / 48

private theorem fastBlkSelQ_eq {s : List Bool}
    (hratio : 3 ^ shortcutOnes (asyncBlocksWord block5Base tail3 s) ≤
      2 ^ (asyncBlocksWord block5Base tail3 s).length)
    (j : ℕ) : fastBlkSelQ s j = blkSelQ s j := by
  set w := asyncBlocksWord block5Base tail3 s
  set sj := rotateWordLeft j s
  set wj := asyncBlocksWord block5Base tail3 sj
  have hwf := congrArg Prod.fst (fastOnesDrift_eq w)
  have hwjs := congrArg Prod.snd (fastOnesDrift_eq wj)
  have hD_eq : cycleDen wj = cycleDen w := rotateWordLeft_asyncBlocksWord_den block5Base tail3 j s
  have hones_eq : shortcutOnes wj = shortcutOnes w := by
    dsimp [wj, sj, w]
    rw [asyncBlocksWord_shortcutOnes, asyncBlocksWord_shortcutOnes,
      list_count_rotateWordLeft false j s, list_count_rotateWordLeft true j s]
  have hlen_eq : wj.length = w.length := by
    dsimp [wj, sj, w]
    rw [asyncBlocksWord_length, asyncBlocksWord_length,
      list_count_rotateWordLeft false j s, list_count_rotateWordLeft true j s]
  have hratio_j : 3 ^ shortcutOnes wj ≤ 2 ^ wj.length := by
    rw [hones_eq, hlen_eq]; exact hratio
  have hDz : ((cycleDen wj : ℕ) : ℤ) = (2 : ℤ) ^ wj.length - (3 : ℤ) ^ shortcutOnes wj := by
    unfold cycleDen; rw [Nat.cast_sub hratio_j]; push_cast; rfl
  have hid := asyncBlocksWord_drift_det_identity block5Base tail3 sj
  have hspec : block5Base.length = 5 ∧ shortcutOnes block5Base = 3 ∧
      shortcutWordDrift block5Base = 23 ∧ 3 ^ 3 ≤ 2 ^ 5 := by decide
  rw [hspec.1, hspec.2.1, hspec.2.2.1, five_three_async_det_eq] at hid
  rw [← hDz, hD_eq] at hid
  have hden_val : 2 ^ w.length - 3 ^ (fastOnesDrift w).1 = cycleDen w := by
    rw [hwf]; rfl
  have hnum_eq : 5 * (fastOnesDrift wj).2 - 23 * (2 ^ w.length - 3 ^ (fastOnesDrift w).1) =
      48 * asyncSelPoly block5Base tail3 sj := by
    rw [hwjs, hden_val]
    zify
    have h48 : (48 : ℤ) * (asyncSelPoly block5Base tail3 sj : ℤ) =
        5 * (shortcutWordDrift wj : ℤ) - 23 * (cycleDen w : ℤ) := by
      norm_num at hid ⊢
      linarith
    have hle : 23 * cycleDen w ≤ 5 * shortcutWordDrift wj := by
      zify; linarith [Int.natCast_nonneg (asyncSelPoly block5Base tail3 sj)]
    rw [Nat.cast_sub hle]
    push_cast
    linarith
  unfold fastBlkSelQ blkSelQ
  change (5 * (fastOnesDrift wj).2 - 23 * (2 ^ w.length - 3 ^ (fastOnesDrift w).1)) / 48 =
    asyncSelPoly block5Base tail3 sj
  rw [hnum_eq, Nat.mul_div_right _ (by decide)]

private def fastAdjShiftDiffU (s : List Bool) (j : ℕ) : ℕ :=
  Int.natAbs ((fastBlkSelQ s (j + 1) : ℤ) - (fastBlkSelQ s j : ℤ))

private theorem fastAdjShiftDiffU_eq {s : List Bool}
    (hratio : 3 ^ shortcutOnes (asyncBlocksWord block5Base tail3 s) ≤
      2 ^ (asyncBlocksWord block5Base tail3 s).length)
    (j : ℕ) : fastAdjShiftDiffU s j = adjShiftDiffU s j := by
  unfold fastAdjShiftDiffU adjShiftDiffU
  rw [fastBlkSelQ_eq hratio (j + 1), fastBlkSelQ_eq hratio j]

private def checkAllAdjShiftGtScaled (s : List Bool) (numScale denScale : ℕ) : Bool :=
  let w := asyncBlocksWord block5Base tail3 s
  let D := 2 ^ w.length - 3 ^ (fastOnesDrift w).1
  (List.range s.length).all fun j =>
    decide (numScale * D < denScale * fastAdjShiftDiffU s j)

private theorem checkAllAdjShiftGtScaled_sound {s : List Bool} {numScale denScale : ℕ}
    (hratio : 3 ^ shortcutOnes (asyncBlocksWord block5Base tail3 s) ≤
      2 ^ (asyncBlocksWord block5Base tail3 s).length)
    (hc : checkAllAdjShiftGtScaled s numScale denScale = true) :
    ∀ j, j < s.length →
      numScale * cycleDen (asyncBlocksWord block5Base tail3 s) < denScale * adjShiftDiffU s j := by
  intro j hj
  unfold checkAllAdjShiftGtScaled at hc
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  have hlt := hc j hj
  have hf := congrArg Prod.fst (fastOnesDrift_eq (asyncBlocksWord block5Base tail3 s))
  rw [hf] at hlt
  rw [fastAdjShiftDiffU_eq hratio j] at hlt
  exact hlt

/-! ## 2. Exact Ternary Lattice Linear Combination (`I1-b` Survivor Witness) -/

/-- Exact ternary coefficient list `c ∈ {-1, 0, 1}^17` discovered by `scan_shift_lattice.py`. -/
def evader65TernaryCoeffs : List ℤ :=
  [0, 0, 1, -1, -1, -1, 0, 1, -1, 0, 0, 1, 1, 1, 0, -1, 0]

/-- Signed ternary combination `∑_{j=0}^{s.length - 1} c_j * Q_j`. -/
def ternaryLatticeSum (s : List Bool) (cs : List ℤ) : ℤ :=
  ((List.range s.length).zip cs).foldl (fun acc (idx_c : ℕ × ℤ) => acc + idx_c.2 * (blkSelQ s idx_c.1 : ℤ)) 0

private def fastTernaryLatticeSum (s : List Bool) (cs : List ℤ) : ℤ :=
  ((List.range s.length).zip cs).foldl (fun acc (idx_c : ℕ × ℤ) => acc + idx_c.2 * (fastBlkSelQ s idx_c.1 : ℤ)) 0

private theorem fastTernaryLatticeSum_eq {s : List Bool}
    (hratio : 3 ^ shortcutOnes (asyncBlocksWord block5Base tail3 s) ≤
      2 ^ (asyncBlocksWord block5Base tail3 s).length)
    (cs : List ℤ) : fastTernaryLatticeSum s cs = ternaryLatticeSum s cs := by
  unfold fastTernaryLatticeSum ternaryLatticeSum
  have hf : (fun acc (idx_c : ℕ × ℤ) => acc + idx_c.2 * (fastBlkSelQ s idx_c.1 : ℤ)) =
      (fun acc (idx_c : ℕ × ℤ) => acc + idx_c.2 * (blkSelQ s idx_c.1 : ℤ)) := by
    funext acc idx_c
    rw [fastBlkSelQ_eq hratio idx_c.1]
  rw [hf]

private theorem evader65_adj_shift_gt_1082_pct :
    checkAllAdjShiftGtScaled sEvader65 1082 100 = true := by
  set_option maxRecDepth 16384 in set_option exponentiation.threshold 256 in decide

private theorem evader65_ternary_short_dec :
    let w := wEvader65
    let D := 2 ^ w.length - 3 ^ (fastOnesDrift w).1
    let val := Int.natAbs (fastTernaryLatticeSum sEvader65 evader65TernaryCoeffs)
    evader65TernaryCoeffs.length = sEvader65.length ∧
    evader65TernaryCoeffs.all (fun c => decide (c = -1 ∨ c = 0 ∨ c = 1)) = true ∧
    0 < val ∧ 360000 * val < D := by
  set_option maxRecDepth 16384 in set_option exponentiation.threshold 256 in decide

/-! ## 3. Main Side-B Barrier & Side-A Survivor Witness Theorems -/

/-- **Side B Barrier (`FI-005`):** on `wEvader65` (`S = 65, A = 41, N = 17`), `2^27 < D`, `D ∤ drift`,
and **every** adjacent 1-shift difference satisfies `1082 * D < 100 * |Q_{j+1} - Q_j|` (`> 10.82 * D`),
refuting the adjacent 1-shift sub-modulus ansatz class. -/
theorem adjacent_shift_diff_evader65_barrier :
    wEvader65.length = 65 ∧ shortcutOnes wEvader65 = 41 ∧
    sEvader65.length = 17 ∧
    2 ^ 27 < cycleDen wEvader65 ∧
    ¬ (cycleDen wEvader65 ∣ shortcutWordDrift wEvader65) ∧
    (∀ j, j < 17 → 1082 * cycleDen wEvader65 < 100 * adjShiftDiffU sEvader65 j) := by
  rcases async_smooth_det_submodulus_evader_barrier.2 with
    ⟨hlen, hones, _, hD, _, _, _, _, _, _, hnd⟩
  have hratio65 : 3 ^ shortcutOnes wEvader65 ≤ 2 ^ wEvader65.length := by
    rw [hlen, hones]; set_option exponentiation.threshold 256 in decide
  have hslen : sEvader65.length = 17 := by decide
  refine ⟨hlen, hones, hslen, hD, hnd, ?_⟩
  intro j hj
  exact checkAllAdjShiftGtScaled_sound hratio65 evader65_adj_shift_gt_1082_pct j (by rw [hslen]; exact hj)

/-- **Side A Survivor Witness (`I1-b`):** on the exact same evader `wEvader65` breaking `FI-005`,
the ternary vector `evader65TernaryCoeffs ∈ {-1, 0, 1}^17` satisfies
`0 < |ternaryLatticeSum sEvader65 evader65TernaryCoeffs|` and
`360000 * |ternaryLatticeSum sEvader65 evader65TernaryCoeffs| < cycleDen wEvader65`. -/
theorem ternary_lattice_short_vector_evader65_witness :
    evader65TernaryCoeffs.length = 17 ∧
    (∀ c ∈ evader65TernaryCoeffs, c = -1 ∨ c = 0 ∨ c = 1) ∧
    0 < Int.natAbs (ternaryLatticeSum sEvader65 evader65TernaryCoeffs) ∧
    360000 * Int.natAbs (ternaryLatticeSum sEvader65 evader65TernaryCoeffs) < cycleDen wEvader65 := by
  rcases async_smooth_det_submodulus_evader_barrier.2 with
    ⟨hlen, hones, _, _, _, _, _, _, _, _, _⟩
  have hratio65 : 3 ^ shortcutOnes wEvader65 ≤ 2 ^ wEvader65.length := by
    rw [hlen, hones]; set_option exponentiation.threshold 256 in decide
  have hf1 := congrArg Prod.fst (fastOnesDrift_eq wEvader65)
  have hdec := evader65_ternary_short_dec
  dsimp only at hdec
  rw [hf1, fastTernaryLatticeSum_eq hratio65] at hdec
  have hslen : sEvader65.length = 17 := by decide
  refine ⟨by rw [hdec.1, hslen], ?_, hdec.2.2.1, hdec.2.2.2⟩
  intro c hc
  have hall := List.all_eq_true.mp hdec.2.1 c hc
  exact decide_eq_true_eq.mp hall

end CollatzSynthesis.AdjacentShiftEvaderBarrier
