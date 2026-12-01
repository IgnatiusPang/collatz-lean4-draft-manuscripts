/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AsyncSmoothDetFloor
import CollatzAnalytic.MyhillPythagoreanSpread

/-!
# Barrier `B-67`: Sharp Asynchronous Smooth-`det` Sub-Modulus Evader (`s = (0,0,1,0,0,1,0,1,1)`)

Refutes fixed-generator smooth-`det` sub-modulus squeezes once `x_min` clears `(2^a * 3^b - d_U) / D_U`
(here `x_min ≥ 5` for `(U, V) = (11010, 110)`, `det = 48`), inside the asynchronous unequal-length
`Δ(w) = 2`, strict-spread `< 4`, coprime `(S, A)` frontier:

1. **Sharp Threshold Evader `wEvader37` (`s = [false, false, true, false, false, true, false, true, true]`):**
   - `S = 37`, `A = 23`, `Nat.Coprime 37 23`, `D = 2^37 - 3^23 = 43,295,774,645 > 2^27`;
   - Exact Myhill dissonance `Δ = 2` and strict spread `< 4` (`≈ 3.2496 < 4`);
   - `NoCyclicTripleRun sEvader37` (`max_block_run = 2`) and exact `min_self_hamming = 6` across all `36` non-trivial cyclic shifts;
   - Every block-boundary rotation `j < 9` satisfies `(48 : ℤ) ∣ Q_U` (`Q_U = (5 * drift - 23 * D) / 48`) **AND** `D < Q_U` (`min |Q_U|/D ≈ 1.0049 > 1`, `min x_r > 14 > 5`), yet `D ∤ drift`.
2. **Dual-Generator Companion `wEvader65` (`S = 65, A = 41` on `{11010, 110}^*`):**
   - `Nat.Coprime 65 41`, `2^27 < cycleDen wEvader65`, `Δ = 2`, strict spread `< 4`,
     `NoCyclicTripleRun sEvader65`, `min_self_hamming ≥ 8`;
   - Clears BOTH smooth-`det` sub-modulus squeezes simultaneously across all `17` block rotations
     (`D < Q_U` AND `D < |Q_V|`), yet `D ∤ drift`.
-/

namespace CollatzSynthesis.AsyncSmoothDetEvaderBarrier

open CollatzLean
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.MyhillPythagoreanSpread
open CollatzAnalytic.SynchronousBlockSubshiftClosure
open CollatzAnalytic.AsyncSmoothDetFloor

/-! ## 1. Fast Reflected Pure-Kernel Checkers & Soundness -/

/-- Hamming distance between two Boolean words of equal length. -/
def hammingDist : List Bool → List Bool → ℕ
  | [], [] => 0
  | a :: as, b :: bs => (if a != b then 1 else 0) + hammingDist as bs
  | _, _ => 0

/-- Computable Boolean check for existence of a Myhill dissonance witness `= d`. -/
def checkExistsMyhillDeltaEq (w : List Bool) (d : ℕ) : Bool :=
  (List.range w.length).any fun k =>
    (List.range w.length).any fun r₁ =>
      (List.range w.length).any fun r₂ =>
        decide (spanWeight (bitAt w) k r₁ = spanWeight (bitAt w) k r₂ + d)

theorem checkExistsMyhillDeltaEq_sound {w : List Bool} {d : ℕ}
    (hc : checkExistsMyhillDeltaEq w d = true) :
    ∃ k r₁ r₂, k < w.length ∧ r₁ < w.length ∧ r₂ < w.length ∧
      spanWeight (bitAt w) k r₁ = spanWeight (bitAt w) k r₂ + d := by
  unfold checkExistsMyhillDeltaEq at hc
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at hc
  rcases hc with ⟨k, hk, r₁, hr₁, r₂, hr₂, heq⟩
  exact ⟨k, r₁, r₂, hk, hr₁, hr₂, heq⟩

/-- Computable Boolean check that every non-trivial rotation differs by at least `lb` bits. -/
def checkMinRotHammingGe (w : List Bool) (lb : ℕ) : Bool :=
  (List.range w.length).all fun r =>
    if r = 0 then true else decide (lb ≤ hammingDist w (rotateWordLeft r w))

theorem checkMinRotHammingGe_sound {w : List Bool} {lb : ℕ}
    (hc : checkMinRotHammingGe w lb = true) :
    ∀ r, 1 ≤ r → r < w.length → lb ≤ hammingDist w (rotateWordLeft r w) := by
  intro r hr1 hr
  unfold checkMinRotHammingGe at hc
  simp only [List.all_eq_true, List.mem_range] at hc
  have hspec := hc r hr
  have hne : r ≠ 0 := by omega
  simp only [hne, ↓reduceIte, decide_eq_true_eq] at hspec
  exact hspec

private theorem foldl_max_ge_init (ls : List ℕ) (acc : ℕ) : acc ≤ ls.foldl max acc := by
  induction ls generalizing acc with
  | nil => exact le_refl acc
  | cons y ys ih =>
    rw [List.foldl_cons]
    exact le_trans (le_max_left acc y) (ih (max acc y))

private theorem foldl_min_le_init (ls : List ℕ) (acc : ℕ) : ls.foldl min acc ≤ acc := by
  induction ls generalizing acc with
  | nil => exact le_refl acc
  | cons y ys ih =>
    rw [List.foldl_cons]
    exact le_trans (ih (min acc y)) (min_le_left acc y)

private theorem foldl_max_ge_of_mem {l : List ℕ} {init x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htail
    · exact le_trans (le_max_right init x) (foldl_max_ge_init as (max init x))
    · exact ih htail

private theorem foldl_min_le_of_mem {l : List ℕ} {init x : ℕ} (hx : x ∈ l) :
    l.foldl min init ≤ x := by
  induction l generalizing init with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htail
    · exact le_trans (foldl_min_le_init as (min init x)) (min_le_right init x)
    · exact ih htail

private def fastRotC (w : List Bool) (r : ℕ) : ℕ :=
  (fastOnesDrift (rotateWordLeft r w)).2

private theorem fastRotC_eq (w : List Bool) (r : ℕ) : fastRotC w r = rotC w r := by
  unfold fastRotC rotC
  exact congrArg Prod.snd (fastOnesDrift_eq (rotateWordLeft r w))

private def checkMyhillDeltaLeFast (w : List Bool) (d : ℕ) : Bool :=
  (List.range w.length).all fun k =>
    let wts := (List.range w.length).map (spanWeight (bitAt w) k)
    let wMax := wts.foldl max 0
    let wMin := wts.foldl min w.length
    decide (wMax ≤ wMin + d)

private theorem checkMyhillDeltaLeFast_sound {w : List Bool} {d : ℕ}
    (hc : checkMyhillDeltaLeFast w d = true) :
    ∀ k r₁ r₂, k < w.length → r₁ < w.length → r₂ < w.length →
      spanWeight (bitAt w) k r₁ ≤ spanWeight (bitAt w) k r₂ + d := by
  intro k r₁ r₂ hk hr₁ hr₂
  unfold checkMyhillDeltaLeFast at hc
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  have hchk := hc k hk
  let wts := (List.range w.length).map (spanWeight (bitAt w) k)
  have hmem1 : spanWeight (bitAt w) k r₁ ∈ wts :=
    List.mem_map.mpr ⟨r₁, List.mem_range.mpr hr₁, rfl⟩
  have hmem2 : spanWeight (bitAt w) k r₂ ∈ wts :=
    List.mem_map.mpr ⟨r₂, List.mem_range.mpr hr₂, rfl⟩
  have hmax := foldl_max_ge_of_mem (l := wts) (init := 0) hmem1
  have hmin := foldl_min_le_of_mem (l := wts) (init := w.length) hmem2
  change wts.foldl max 0 ≤ wts.foldl min w.length + d at hchk
  omega

private def checkStrictSpreadLtFourFast (w : List Bool) : Bool :=
  let cs := (List.range w.length).map (fastRotC w)
  let cMax := cs.foldl max 0
  let cMin := cs.foldl min (fastRotC w 0)
  decide (0 < cMin ∧ cMax < 4 * cMin)

private theorem checkStrictSpreadLtFourFast_sound {w : List Bool}
    (hc : checkStrictSpreadLtFourFast w = true) :
    ∀ r₁ r₂, r₁ < w.length → r₂ < w.length → rotC w r₁ < 4 * rotC w r₂ := by
  intro r₁ r₂ hr₁ hr₂
  unfold checkStrictSpreadLtFourFast at hc
  simp only [decide_eq_true_eq] at hc
  let cs := (List.range w.length).map (fastRotC w)
  change 0 < cs.foldl min (fastRotC w 0) ∧ cs.foldl max 0 < 4 * cs.foldl min (fastRotC w 0) at hc
  have hmem1 : fastRotC w r₁ ∈ cs := List.mem_map.mpr ⟨r₁, List.mem_range.mpr hr₁, rfl⟩
  have hmem2 : fastRotC w r₂ ∈ cs := List.mem_map.mpr ⟨r₂, List.mem_range.mpr hr₂, rfl⟩
  have hmax := foldl_max_ge_of_mem (l := cs) (init := 0) hmem1
  have hmin := foldl_min_le_of_mem (l := cs) (init := fastRotC w 0) hmem2
  rw [← fastRotC_eq w r₁, ← fastRotC_eq w r₂]
  omega

private def checkAllRotsMulGt (w : List Bool) (k : ℕ) : Bool :=
  let D := 2 ^ w.length - 3 ^ (fastOnesDrift w).1
  (List.range w.length).all fun r => decide (k * D < fastRotC w r)

private theorem checkAllRotsMulGt_sound {w : List Bool} {k : ℕ}
    (hc : checkAllRotsMulGt w k = true) :
    ∀ r, r < w.length → k * cycleDen w < rotC w r := by
  intro r hr
  unfold checkAllRotsMulGt at hc
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  have hlt := hc r hr
  have hf := congrArg Prod.fst (fastOnesDrift_eq w)
  rw [hf] at hlt
  rw [fastRotC_eq] at hlt
  exact hlt

/-- Cyclic selector property: no 3 consecutive identical blocks anywhere around the cycle. -/
def NoCyclicTripleRun (s : List Bool) : Prop :=
  ∀ j, j < s.length →
    ¬ ((rotateWordLeft j s).take 3 = [false, false, false] ∨
       (rotateWordLeft j s).take 3 = [true, true, true])

private def checkNoCyclicTripleRun (s : List Bool) : Bool :=
  (List.range s.length).all fun j =>
    let t := (rotateWordLeft j s).take 3
    decide (t ≠ [false, false, false] ∧ t ≠ [true, true, true])

private theorem checkNoCyclicTripleRun_sound {s : List Bool}
    (hc : checkNoCyclicTripleRun s = true) : NoCyclicTripleRun s := by
  intro j hj
  unfold checkNoCyclicTripleRun at hc
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  have h := hc j hj
  rintro (h1 | h2)
  · exact h.1 h1
  · exact h.2 h2

private def checkAllBlockRotsUGtDen (s : List Bool) : Bool :=
  let w := asyncBlocksWord block5Base tail3 s
  let D := 2 ^ w.length - 3 ^ (fastOnesDrift w).1
  (List.range s.length).all fun j =>
    let wj := asyncBlocksWord block5Base tail3 (rotateWordLeft j s)
    decide ((48 + 23) * D < 5 * (fastOnesDrift wj).2)

private theorem checkAllBlockRotsUGtDen_sound {s : List Bool}
    (hratio : 3 ^ shortcutOnes (asyncBlocksWord block5Base tail3 s) ≤
      2 ^ (asyncBlocksWord block5Base tail3 s).length)
    (hc : checkAllBlockRotsUGtDen s = true) :
    ∀ j, j < s.length →
      cycleDen (asyncBlocksWord block5Base tail3 s) <
        asyncSelPoly block5Base tail3 (rotateWordLeft j s) := by
  intro j hj
  unfold checkAllBlockRotsUGtDen at hc
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  have hlt := hc j hj
  set w := asyncBlocksWord block5Base tail3 s
  set sj := rotateWordLeft j s
  set wj := asyncBlocksWord block5Base tail3 sj
  have hwf := congrArg Prod.fst (fastOnesDrift_eq w)
  have hwjs := congrArg Prod.snd (fastOnesDrift_eq wj)
  rw [hwf, hwjs] at hlt
  have hD_eq : cycleDen wj = cycleDen w := rotateWordLeft_asyncBlocksWord_den block5Base tail3 j s
  have hid := asyncBlocksWord_drift_det_identity block5Base tail3 sj
  have hspec : block5Base.length = 5 ∧ shortcutOnes block5Base = 3 ∧
      shortcutWordDrift block5Base = 23 ∧ 3 ^ 3 ≤ 2 ^ 5 := by decide
  rw [hspec.1, hspec.2.1, hspec.2.2.1, five_three_async_det_eq] at hid
  have hratio_le : 3 ^ shortcutOnes wj ≤ 2 ^ wj.length := by
    have hones_eq : shortcutOnes wj = shortcutOnes w := by
      dsimp [wj, sj, w]
      rw [asyncBlocksWord_shortcutOnes, asyncBlocksWord_shortcutOnes,
        list_count_rotateWordLeft false j s, list_count_rotateWordLeft true j s]
    have hlen_eq : wj.length = w.length := by
      dsimp [wj, sj, w]
      rw [asyncBlocksWord_length, asyncBlocksWord_length,
        list_count_rotateWordLeft false j s, list_count_rotateWordLeft true j s]
    rw [hones_eq, hlen_eq]
    exact hratio
  have hDz : ((cycleDen wj : ℕ) : ℤ) = (2 : ℤ) ^ wj.length - (3 : ℤ) ^ shortcutOnes wj := by
    unfold cycleDen; rw [Nat.cast_sub hratio_le]; push_cast; rfl
  rw [← hDz, hD_eq] at hid
  zify at hlt ⊢
  change ((48 : ℤ) + 23) * (cycleDen w : ℤ) < 5 * (shortcutWordDrift wj : ℤ) at hlt
  norm_num at hid
  linarith

private def checkAllBlockRotsVGtDen (s : List Bool) : Bool :=
  let w := asyncBlocksWord block5Base tail3 s
  let D := 2 ^ w.length - 3 ^ (fastOnesDrift w).1
  (List.range s.length).all fun j =>
    let wj := asyncBlocksWord block5Base tail3 (rotateWordLeft j s)
    decide (48 * D < (fastOnesDrift wj).2 + 5 * D)

private theorem checkAllBlockRotsVGtDen_sound {s : List Bool}
    (hc : checkAllBlockRotsVGtDen s = true) :
    ∀ j, j < s.length →
      48 * cycleDen (asyncBlocksWord block5Base tail3 s) <
        shortcutWordDrift (asyncBlocksWord block5Base tail3 (rotateWordLeft j s)) +
          5 * cycleDen (asyncBlocksWord block5Base tail3 s) := by
  intro j hj
  unfold checkAllBlockRotsVGtDen at hc
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  have hlt := hc j hj
  have hwf := congrArg Prod.fst (fastOnesDrift_eq (asyncBlocksWord block5Base tail3 s))
  have hwjs := congrArg Prod.snd (fastOnesDrift_eq (asyncBlocksWord block5Base tail3 (rotateWordLeft j s)))
  rw [hwf, hwjs] at hlt
  exact hlt

/-! ## 2. Concrete Evaders `wEvader37` (`s = (0,0,1,0,0,1,0,1,1)`) & `wEvader65` (`B-67`) -/

/-- Sharp `37`-bit asynchronous evader selector `s = (0,0,1,0,0,1,0,1,1)` on `{11010, 110}^*`. -/
def sEvader37 : List Bool := [false, false, true, false, false, true, false, true, true]

/-- `37`-bit word `asyncBlocksWord block5Base tail3 sEvader37` (`S = 37, A = 23, gcd(37, 23) = 1`). -/
def wEvader37 : List Bool := asyncBlocksWord block5Base tail3 sEvader37

/-- Dual-generator `65`-bit asynchronous evader selector (`7` copies of `11010`, `10` of `110`). -/
def sEvader65 : List Bool :=
  [true, false, true, false, false, true, true, false, true, false, true, true, false, true, true, false, true]

/-- `65`-bit dual-generator word (`S = 65, A = 41, gcd(65, 41) = 1`), clearing BOTH `Q_U/D > 1`
AND `|Q_V|/D > 1` across every block boundary. -/
def wEvader65 : List Bool := asyncBlocksWord block5Base tail3 sEvader65

private theorem wEvader37_basic :
    wEvader37.length = 37 ∧ (fastOnesDrift wEvader37).1 = 23 ∧ Nat.Coprime 37 23 ∧
    2 ^ 27 < 2 ^ 37 - 3 ^ 23 ∧
    ¬ ((2 ^ 37 - 3 ^ 23) ∣ (fastOnesDrift wEvader37).2) ∧
    (rotateWordLeft 0 sEvader37).take 2 = [false, false] := by
  set_option exponentiation.threshold 256 in decide

private theorem wEvader37_delta_le : checkMyhillDeltaLeFast wEvader37 2 = true := by
  set_option maxRecDepth 8192 in decide

private theorem wEvader37_delta_eq : checkExistsMyhillDeltaEq wEvader37 2 = true := by
  set_option maxRecDepth 8192 in decide

private theorem wEvader37_spread : checkStrictSpreadLtFourFast wEvader37 = true := by
  set_option maxRecDepth 8192 in set_option exponentiation.threshold 256 in decide

private theorem wEvader37_no_triple : checkNoCyclicTripleRun sEvader37 = true := by
  decide

private theorem wEvader37_min_ham : checkMinRotHammingGe wEvader37 6 = true := by
  set_option maxRecDepth 8192 in decide

private theorem wEvader37_exact_ham6 :
    ∃ r, 1 ≤ r ∧ r < 37 ∧ hammingDist wEvader37 (rotateWordLeft r wEvader37) = 6 := by
  refine ⟨13, by decide, by decide, ?_⟩
  decide

private theorem wEvader37_rot_gt14 : checkAllRotsMulGt wEvader37 14 = true := by
  set_option maxRecDepth 8192 in set_option exponentiation.threshold 256 in decide

private theorem wEvader37_blk_qu_gt : checkAllBlockRotsUGtDen sEvader37 = true := by
  set_option maxRecDepth 8192 in set_option exponentiation.threshold 256 in decide

private theorem wEvader65_basic :
    wEvader65.length = 65 ∧ (fastOnesDrift wEvader65).1 = 41 ∧ Nat.Coprime 65 41 ∧
    2 ^ 27 < 2 ^ 65 - 3 ^ 41 ∧
    ¬ ((2 ^ 65 - 3 ^ 41) ∣ (fastOnesDrift wEvader65).2) := by
  set_option maxRecDepth 8192 in set_option exponentiation.threshold 256 in decide

private theorem wEvader65_delta_le : checkMyhillDeltaLeFast wEvader65 2 = true := by
  set_option maxRecDepth 16384 in decide

private theorem wEvader65_delta_eq : checkExistsMyhillDeltaEq wEvader65 2 = true := by
  set_option maxRecDepth 16384 in decide

private theorem wEvader65_spread : checkStrictSpreadLtFourFast wEvader65 = true := by
  set_option maxRecDepth 16384 in set_option exponentiation.threshold 256 in decide

private theorem wEvader65_no_triple : checkNoCyclicTripleRun sEvader65 = true := by
  decide

private theorem wEvader65_min_ham : checkMinRotHammingGe wEvader65 8 = true := by
  set_option maxRecDepth 16384 in decide

private theorem wEvader65_blk_qu_gt : checkAllBlockRotsUGtDen sEvader65 = true := by
  set_option maxRecDepth 16384 in set_option exponentiation.threshold 256 in decide

private theorem wEvader65_blk_qv_gt : checkAllBlockRotsVGtDen sEvader65 = true := by
  set_option maxRecDepth 16384 in set_option exponentiation.threshold 256 in decide

/-! ## 3. Barrier `B-67` Main Theorem -/

/-- **Barrier `B-67` (`async_smooth_det_submodulus_evader_barrier`):**
fixed-generator `{2, 3}`-smooth `stammerDet` congruence + sub-modulus `|Q| < D` squeezes break on
the coprime, `Δ = 2`, strict-spread `< 4`, non-triple-run asynchronous `{11010, 110}^*` frontier
once `x_min` exceeds `(2^a * 3^b - d_U) / D_U`:
1. `wEvader37` (`s = (0,0,1,0,0,1,0,1,1)`, `S = 37, A = 23, gcd = 1, D = 43,295,774,645 > 2^27`)
   has `Δ = 2`, spread `< 4`, `NoCyclicTripleRun`, `min_self_hamming = 6`, `14 < x_r` everywhere,
   satisfies `48 ∣ (5 * drift - 23 * D)` and `D < asyncSelPoly` (`Q_U / D > 1`) across all `9`
   block rotations, yet `D ∤ drift`.
2. `wEvader65` (`S = 65, A = 41, gcd = 1, D > 2^27`) simultaneously defeats BOTH `U` (`Q_U / D > 1`)
   and `V` (`|Q_V| / D > 1`) smooth-`det` sub-modulus squeezes across all `17` block rotations while
   maintaining `Δ = 2`, spread `< 4`, `NoCyclicTripleRun`, `min_self_hamming ≥ 8`, and `D ∤ drift`. -/
-- [Manuscript: Section 5, Table 2 (tab:barriers)]
theorem async_smooth_det_submodulus_evader_barrier :
    (wEvader37.length = 37 ∧ shortcutOnes wEvader37 = 23 ∧ Nat.Coprime 37 23 ∧
      2 ^ 27 < cycleDen wEvader37 ∧
      (∀ k r₁ r₂, k < 37 → r₁ < 37 → r₂ < 37 →
        spanWeight (bitAt wEvader37) k r₁ ≤ spanWeight (bitAt wEvader37) k r₂ + 2) ∧
      (∃ k r₁ r₂, k < 37 ∧ r₁ < 37 ∧ r₂ < 37 ∧
        spanWeight (bitAt wEvader37) k r₁ = spanWeight (bitAt wEvader37) k r₂ + 2) ∧
      (∀ r₁ r₂, r₁ < 37 → r₂ < 37 → rotC wEvader37 r₁ < 4 * rotC wEvader37 r₂) ∧
      (NoCyclicTripleRun sEvader37 ∧ (rotateWordLeft 0 sEvader37).take 2 = [false, false]) ∧
      ((∀ r, 1 ≤ r → r < 37 → 6 ≤ hammingDist wEvader37 (rotateWordLeft r wEvader37)) ∧
        (∃ r, 1 ≤ r ∧ r < 37 ∧ hammingDist wEvader37 (rotateWordLeft r wEvader37) = 6)) ∧
      (∀ r, r < 37 → 14 * cycleDen wEvader37 < rotC wEvader37 r) ∧
      (∀ j, j < 9 →
        (48 : ℤ) ∣ (5 * (shortcutWordDrift (asyncBlocksWord block5Base tail3 (rotateWordLeft j sEvader37)) : ℤ) -
          23 * (cycleDen wEvader37 : ℤ)) ∧
        cycleDen wEvader37 < asyncSelPoly block5Base tail3 (rotateWordLeft j sEvader37)) ∧
      ¬ (cycleDen wEvader37 ∣ shortcutWordDrift wEvader37)) ∧
    (wEvader65.length = 65 ∧ shortcutOnes wEvader65 = 41 ∧ Nat.Coprime 65 41 ∧
      2 ^ 27 < cycleDen wEvader65 ∧
      (∀ k r₁ r₂, k < 65 → r₁ < 65 → r₂ < 65 →
        spanWeight (bitAt wEvader65) k r₁ ≤ spanWeight (bitAt wEvader65) k r₂ + 2) ∧
      (∃ k r₁ r₂, k < 65 ∧ r₁ < 65 ∧ r₂ < 65 ∧
        spanWeight (bitAt wEvader65) k r₁ = spanWeight (bitAt wEvader65) k r₂ + 2) ∧
      (∀ r₁ r₂, r₁ < 65 → r₂ < 65 → rotC wEvader65 r₁ < 4 * rotC wEvader65 r₂) ∧
      NoCyclicTripleRun sEvader65 ∧
      (∀ r, 1 ≤ r → r < 65 → 8 ≤ hammingDist wEvader65 (rotateWordLeft r wEvader65)) ∧
      (∀ j, j < 17 →
        cycleDen wEvader65 < asyncSelPoly block5Base tail3 (rotateWordLeft j sEvader65) ∧
        48 * cycleDen wEvader65 <
          shortcutWordDrift (asyncBlocksWord block5Base tail3 (rotateWordLeft j sEvader65)) +
            5 * cycleDen wEvader65) ∧
      ¬ (cycleDen wEvader65 ∣ shortcutWordDrift wEvader65)) := by
  have hb37 := wEvader37_basic
  have hf37_1 : shortcutOnes wEvader37 = 23 := (congrArg Prod.fst (fastOnesDrift_eq wEvader37)).symm.trans hb37.2.1
  have hf37_2 : (fastOnesDrift wEvader37).2 = shortcutWordDrift wEvader37 := congrArg Prod.snd (fastOnesDrift_eq wEvader37)
  have hD37 : 2 ^ 27 < cycleDen wEvader37 := by
    unfold cycleDen; rw [hb37.1, hf37_1]; exact hb37.2.2.2.1
  have hnd37 : ¬ (cycleDen wEvader37 ∣ shortcutWordDrift wEvader37) := by
    unfold cycleDen
    rw [hb37.1, hf37_1]
    intro hd
    apply hb37.2.2.2.2.1
    rwa [hf37_2]
  have hb65 := wEvader65_basic
  have hf65_1 : shortcutOnes wEvader65 = 41 := (congrArg Prod.fst (fastOnesDrift_eq wEvader65)).symm.trans hb65.2.1
  have hf65_2 : (fastOnesDrift wEvader65).2 = shortcutWordDrift wEvader65 := congrArg Prod.snd (fastOnesDrift_eq wEvader65)
  have hD65 : 2 ^ 27 < cycleDen wEvader65 := by
    unfold cycleDen; rw [hb65.1, hf65_1]; exact hb65.2.2.2.1
  have hnd65 : ¬ (cycleDen wEvader65 ∣ shortcutWordDrift wEvader65) := by
    unfold cycleDen
    rw [hb65.1, hf65_1]
    intro hd
    apply hb65.2.2.2.2
    rwa [hf65_2]
  have hratio37 : 3 ^ shortcutOnes wEvader37 ≤ 2 ^ wEvader37.length := by
    rw [hb37.1, hf37_1]; decide
  have hratio65 : 3 ^ shortcutOnes wEvader65 ≤ 2 ^ wEvader65.length := by
    rw [hb65.1, hf65_1]; set_option exponentiation.threshold 256 in decide
  refine ⟨?_, ?_⟩
  · refine ⟨hb37.1, hf37_1, hb37.2.2.1, hD37, ?_, ?_, ?_,
        ⟨checkNoCyclicTripleRun_sound wEvader37_no_triple, hb37.2.2.2.2.2⟩,
        ⟨?_, wEvader37_exact_ham6⟩, ?_, ?_, hnd37⟩
    · rw [← hb37.1]; exact checkMyhillDeltaLeFast_sound wEvader37_delta_le
    · rw [← hb37.1]; exact checkExistsMyhillDeltaEq_sound wEvader37_delta_eq
    · rw [← hb37.1]; exact checkStrictSpreadLtFourFast_sound wEvader37_spread
    · intro r hr1 hr; exact checkMinRotHammingGe_sound wEvader37_min_ham r hr1 (by rw [hb37.1]; exact hr)
    · intro r hr; exact checkAllRotsMulGt_sound wEvader37_rot_gt14 r (by rw [hb37.1]; exact hr)
    · intro j hj
      have hm := five_three_async_mod_48_and_floor.2.1 (rotateWordLeft j sEvader37)
      have hden_eq := rotateWordLeft_asyncBlocksWord_den block5Base tail3 j sEvader37
      have hlen_eq : (asyncBlocksWord block5Base tail3 (rotateWordLeft j sEvader37)).length = wEvader37.length := by
        dsimp [wEvader37]
        rw [asyncBlocksWord_length, asyncBlocksWord_length,
          list_count_rotateWordLeft false j sEvader37, list_count_rotateWordLeft true j sEvader37]
      have hones_eq : shortcutOnes (asyncBlocksWord block5Base tail3 (rotateWordLeft j sEvader37)) =
          shortcutOnes wEvader37 := by
        dsimp [wEvader37]
        rw [asyncBlocksWord_shortcutOnes, asyncBlocksWord_shortcutOnes,
          list_count_rotateWordLeft false j sEvader37, list_count_rotateWordLeft true j sEvader37]
      have hDz : (cycleDen wEvader37 : ℤ) = (2 : ℤ) ^ wEvader37.length - (3 : ℤ) ^ shortcutOnes wEvader37 := by
        unfold cycleDen; rw [Nat.cast_sub hratio37]; push_cast; rfl
      rw [← hlen_eq, ← hones_eq] at hDz
      rw [← hDz] at hm
      exact ⟨hm, checkAllBlockRotsUGtDen_sound hratio37 wEvader37_blk_qu_gt j hj⟩
  · refine ⟨hb65.1, hf65_1, hb65.2.2.1, hD65, ?_, ?_, ?_,
        checkNoCyclicTripleRun_sound wEvader65_no_triple, ?_, ?_, hnd65⟩
    · rw [← hb65.1]; exact checkMyhillDeltaLeFast_sound wEvader65_delta_le
    · rw [← hb65.1]; exact checkExistsMyhillDeltaEq_sound wEvader65_delta_eq
    · rw [← hb65.1]; exact checkStrictSpreadLtFourFast_sound wEvader65_spread
    · intro r hr1 hr; exact checkMinRotHammingGe_sound wEvader65_min_ham r hr1 (by rw [hb65.1]; exact hr)
    · intro j hj
      exact ⟨checkAllBlockRotsUGtDen_sound hratio65 wEvader65_blk_qu_gt j hj,
        checkAllBlockRotsVGtDen_sound wEvader65_blk_qv_gt j hj⟩

/-- Non-vacuity (`> 2^27` for both `wEvader37` and `wEvader65`) and 5-foil verification. -/
example :
    (2 ^ 27 < cycleDen wEvader37 ∧ ¬ (cycleDen wEvader37 ∣ shortcutWordDrift wEvader37)) ∧
    (2 ^ 27 < cycleDen wEvader65 ∧ ¬ (cycleDen wEvader65 ∣ shortcutWordDrift wEvader65)) ∧
    (2 ^ 3 < 3 ^ 2) ∧
    ((2 : ℤ) ^ 10 - 5 ^ 3 = 899) ∧
    (13 ∣ 13 * 5) :=
  ⟨⟨async_smooth_det_submodulus_evader_barrier.1.2.2.2.1,
      async_smooth_det_submodulus_evader_barrier.1.2.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨async_smooth_det_submodulus_evader_barrier.2.2.2.2.1,
      async_smooth_det_submodulus_evader_barrier.2.2.2.2.2.2.2.2.2.2.2⟩,
    by decide, by decide, by decide⟩

end CollatzSynthesis.AsyncSmoothDetEvaderBarrier

#print axioms CollatzSynthesis.AsyncSmoothDetEvaderBarrier.NoCyclicTripleRun
#print axioms CollatzSynthesis.AsyncSmoothDetEvaderBarrier.async_smooth_det_submodulus_evader_barrier
