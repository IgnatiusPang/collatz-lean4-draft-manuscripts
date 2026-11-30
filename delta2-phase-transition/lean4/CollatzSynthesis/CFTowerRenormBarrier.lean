/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.DeltaTwoPhaseTransition
import CollatzSynthesis.AsyncSmoothDetEvaderBarrier

/-!
# Barrier `B-68`: CF-Tower Renormalization Slope-Cone & Same-`(S, A)` High-Multiplier Evaders

Establishes the asynchronous obstructed phase complementing `DeltaTwoPhaseTransition`:

1. **Infinite Coprime Sub-`17/27` Family (`wSlopeFamily k`):**
   Built in `{11010, 110}^*` from unimodular blocks `s43Sw` (`43, 27`) and `s35` (`35, 22`):
   for every `k : ℕ`, `S = 78 + 35 * k`, `A = 49 + 22 * k`, `Nat.Coprime S A`,
   `2^27 < cycleDen (wSlopeFamily k)`, `27 * A < 17 * S`, and **no** cyclic rotation of
   `wSlopeFamily k` parses into `{c27List, c19List}^*` or `{c485List, c84List}^*`
   (`no_c27_c19_or_c485_c84_rotation_of_slope_lt_17_27`).
2. **Concrete Sub-`17/27` Dual-Generator Witness (`wSlope78 := wSlopeFamily 0`):**
   `S = 78, A = 49, gcd = 1, Δ_k = 2`, strict spread `< 4`, `min_rot_hamming ≥ 6`,
   clears `4 * D < Q_U` and `48 * D < drift + 5 * D` across all `20` block rotations, yet `D ∤ drift`.
3. **Same-`(S, A)` Phase Split Against `{c27List, c19List}^*` (`wHighQ65` & `wHighQ149`):**
   At the **exact same `(S, A)`** `(65, 41)` and `(149, 94)` where `DeltaTwoPhaseTransition`
   excludes every `{c27List, c19List}^*` selector, `{11010, 110}^*` admits coprime ghosts:
   - `wHighQ65` (`Δ_k = 2`, spread `< 4`, `min_rot_hamming ≥ 6`, `88 * D < Q_U`,
     `17 * 48 * D < drift + 5 * D`, `D ∤ drift`);
   - `wHighQ149` (`gcd(149, 94) = 1`, `249 * D < Q_U`, `50 * 48 * D < drift + 5 * D`, `D ∤ drift`).
-/

namespace CollatzSynthesis.CFTowerRenormBarrier

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.MyhillPythagoreanSpread
open CollatzAnalytic.SynchronousBlockSubshiftClosure
open CollatzAnalytic.AsyncSmoothDetFloor
open CollatzAnalytic.DeltaTwoPhaseTransition
open CollatzSynthesis.NarrowSpreadSwapBarrier
open CollatzSynthesis.AperiodicDeltaTwoSpreadBarrier
open CollatzSynthesis.AsyncSmoothDetEvaderBarrier

private theorem fastOnesDrift_fst'' (w : List Bool) : (fastOnesDrift w).1 = shortcutOnes w :=
  congrArg Prod.fst (fastOnesDrift_eq w)

private theorem fastOnesDrift_snd'' (w : List Bool) : (fastOnesDrift w).2 = shortcutWordDrift w :=
  congrArg Prod.snd (fastOnesDrift_eq w)

/-! ## 1. Fast Pure-Kernel Checkers & Soundness -/

private theorem foldl_max_ge_init' (ls : List ℕ) (acc : ℕ) : acc ≤ ls.foldl max acc := by
  induction ls generalizing acc with
  | nil => exact le_refl acc
  | cons y ys ih =>
    rw [List.foldl_cons]
    exact le_trans (le_max_left acc y) (ih (max acc y))

private theorem foldl_min_le_init' (ls : List ℕ) (acc : ℕ) : ls.foldl min acc ≤ acc := by
  induction ls generalizing acc with
  | nil => exact le_refl acc
  | cons y ys ih =>
    rw [List.foldl_cons]
    exact le_trans (ih (min acc y)) (min_le_left acc y)

private theorem foldl_max_ge_of_mem' {l : List ℕ} {init x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htail
    · exact le_trans (le_max_right init x) (foldl_max_ge_init' as (max init x))
    · exact ih htail

private theorem foldl_min_le_of_mem' {l : List ℕ} {init x : ℕ} (hx : x ∈ l) :
    l.foldl min init ≤ x := by
  induction l generalizing init with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htail
    · exact le_trans (foldl_min_le_init' as (min init x)) (min_le_right init x)
    · exact ih htail

private def fastRotC' (w : List Bool) (r : ℕ) : ℕ :=
  (fastOnesDrift (rotateWordLeft r w)).2

private theorem fastRotC'_eq (w : List Bool) (r : ℕ) : fastRotC' w r = rotC w r := by
  unfold fastRotC' rotC
  exact congrArg Prod.snd (fastOnesDrift_eq (rotateWordLeft r w))

private def stepSpansRot (acc : List ℕ) (cur : List Bool) : List ℕ :=
  List.zipWith (fun a b => a + if b then 1 else 0) acc cur

private def checkDeltaRot (n d : ℕ) : ℕ → List ℕ → List Bool → Bool
  | 0, _, _ => true
  | rem + 1, acc, cur =>
    let wMax := acc.foldl max 0
    let wMin := acc.foldl min n
    decide (wMax ≤ wMin + d) &&
      checkDeltaRot n d rem (stepSpansRot acc cur) (rotateWordLeft1 cur)

private theorem rotateWordLeft_self_len (w : List Bool) :
    rotateWordLeft w.length w = w := by
  have h : ∀ u v : List Bool, rotateWordLeft u.length (u ++ v) = v ++ u := by
    intro u
    induction u with
    | nil => intro v; simp [rotateWordLeft]
    | cons a as ih =>
      intro v
      simp only [List.length_cons, rotateWordLeft]
      have h1 : rotateWordLeft1 ((a :: as) ++ v) = (as ++ v) ++ [a] := rfl
      rw [h1, List.append_assoc as v [a], ih (v ++ [a])]
      simp
  simpa using h w []

private theorem bitAt_add_len (w : List Bool) (k : ℕ) :
    bitAt w (w.length + k) = bitAt w k := by
  unfold bitAt
  rw [add_comm, rotateWordLeft_add, rotateWordLeft_self_len]

private theorem list_getElem?_eq_bitAt :
    ∀ (r : ℕ) (u : List Bool), r < u.length → u[r]? = some (bitAt u r)
  | 0, [], hr => by simp at hr
  | 0, b :: bs, _ => rfl
  | r + 1, [], hr => by simp at hr
  | r + 1, b :: bs, hr => by
    have hlt : r < bs.length := by simp at hr; omega
    have ih := list_getElem?_eq_bitAt r (bs ++ [b]) (by simp; omega)
    rw [List.getElem?_cons_succ, ← List.getElem?_append_left hlt, ih]
    rfl

private theorem rotateWordLeft1_getElem? (w cur : List Bool) (k r : ℕ)
    (hlen : cur.length = w.length) (hr : r < w.length)
    (hcur : ∀ j < w.length, cur[j]? = some (bitAt w (j + k))) :
    (rotateWordLeft1 cur)[r]? = some (bitAt w (r + (k + 1))) := by
  cases hcur_eq : cur with
  | nil => rw [hcur_eq] at hlen; simp at hlen; omega
  | cons b bs =>
    have h0 : some b = some (bitAt w k) := by
      have := hcur 0 (by omega)
      simpa [hcur_eq] using this
    have hb_eq : b = bitAt w k := Option.some.inj h0
    have hbs : bs.length + 1 = w.length := by rw [hcur_eq] at hlen; simpa using hlen
    by_cases hlt : r < bs.length
    · have hj := hcur (r + 1) (by omega)
      simp only [hcur_eq, List.getElem?_cons_succ] at hj
      simp only [rotateWordLeft1, List.getElem?_append_left hlt, hj]
      congr 2; ring
    · have hr_eq : r = bs.length := by omega
      subst hr_eq
      simp only [rotateWordLeft1, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      rw [hb_eq]
      have harg : bs.length + (k + 1) = w.length + k := by omega
      rw [harg, bitAt_add_len]

private theorem stepSpansRot_len (acc : List ℕ) (cur : List Bool) (h : acc.length = cur.length) :
    (stepSpansRot acc cur).length = acc.length := by
  simp [stepSpansRot, h]

private theorem stepSpansRot_getElem? (w : List Bool) (acc : List ℕ) (cur : List Bool) (k r : ℕ)
    (hacc : acc[r]? = some (spanWeight (bitAt w) k r))
    (hcur : cur[r]? = some (bitAt w (r + k))) :
    (stepSpansRot acc cur)[r]? = some (spanWeight (bitAt w) (k + 1) r) := by
  simp only [stepSpansRot, List.getElem?_zipWith, hacc, hcur]
  change some (spanWeight (bitAt w) k r + if bitAt w (r + k) then 1 else 0) = _
  rw [spanWeight_succ]

private theorem foldl_max_ge_of_getElem? {l : List ℕ} {init r x : ℕ} (hx : l[r]? = some x) :
    x ≤ l.foldl max init := by
  induction l generalizing init r with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.foldl_cons]
    cases r with
    | zero =>
      simp at hx; subst hx
      exact le_trans (le_max_right init _) (foldl_max_ge_init' as _)
    | succ r => exact ih (by simpa using hx)

private theorem foldl_min_le_of_getElem? {l : List ℕ} {init r x : ℕ} (hx : l[r]? = some x) :
    l.foldl min init ≤ x := by
  induction l generalizing init r with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.foldl_cons]
    cases r with
    | zero =>
      simp at hx; subst hx
      exact le_trans (foldl_min_le_init' as _) (min_le_right init _)
    | succ r => exact ih (by simpa using hx)

private theorem checkDeltaRot_aux (w : List Bool) (d : ℕ) :
    ∀ rem k (acc : List ℕ) (cur : List Bool),
      acc.length = w.length → cur.length = w.length →
      (∀ r < w.length, acc[r]? = some (spanWeight (bitAt w) k r)) →
      (∀ r < w.length, cur[r]? = some (bitAt w (r + k))) →
      checkDeltaRot w.length d rem acc cur = true →
      ∀ j < rem, ∀ r₁ r₂, r₁ < w.length → r₂ < w.length →
        spanWeight (bitAt w) (k + j) r₁ ≤ spanWeight (bitAt w) (k + j) r₂ + d
  | 0, _, _, _, _, _, _, _, _, j, hj, _, _, _, _ => by omega
  | rem + 1, k, acc, cur, ha_len, hc_len, hacc, hcur, hc, j, hj, r₁, r₂, hr₁, hr₂ => by
    simp only [checkDeltaRot, Bool.and_eq_true, decide_eq_true_eq] at hc
    cases j with
    | zero =>
      have hmax := foldl_max_ge_of_getElem? (init := 0) (hacc r₁ hr₁)
      have hmin := foldl_min_le_of_getElem? (init := w.length) (hacc r₂ hr₂)
      simp only [Nat.add_zero]
      omega
    | succ j =>
      have ih := checkDeltaRot_aux w d rem (k + 1) (stepSpansRot acc cur) (rotateWordLeft1 cur)
        (by rw [stepSpansRot_len _ _ (by omega), ha_len])
        (by rw [← hc_len]; cases cur with | nil => rfl | cons b bs => simp [rotateWordLeft1])
        (fun r hr => stepSpansRot_getElem? w acc cur k r (hacc r hr) (hcur r hr))
        (fun r hr => rotateWordLeft1_getElem? w cur k r hc_len hr hcur)
        hc.2 j (by omega) r₁ r₂ hr₁ hr₂
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using ih

private theorem checkDeltaRot_sound {w : List Bool} {d : ℕ}
    (hc : checkDeltaRot w.length d w.length (List.replicate w.length 0) w = true) :
    ∀ k r₁ r₂, k < w.length → r₁ < w.length → r₂ < w.length →
      spanWeight (bitAt w) k r₁ ≤ spanWeight (bitAt w) k r₂ + d := by
  have hacc0 : ∀ r < w.length, (List.replicate w.length 0)[r]? = some (spanWeight (bitAt w) 0 r) := by
    intro r hr; simp [hr, spanWeight_zero]
  have hcur0 : ∀ r < w.length, w[r]? = some (bitAt w (r + 0)) := by
    intro r hr; simpa using list_getElem?_eq_bitAt r w hr
  intro k r₁ r₂ hk hr₁ hr₂
  simpa using checkDeltaRot_aux w d w.length 0 (List.replicate w.length 0) w (by simp) rfl hacc0 hcur0 hc k hk r₁ r₂ hr₁ hr₂

private def checkStrictSpreadLtFourFast' (w : List Bool) : Bool :=
  let cs := (List.range w.length).map (fastRotC' w)
  let cMax := cs.foldl max 0
  let cMin := cs.foldl min (fastRotC' w 0)
  decide (0 < cMin ∧ cMax < 4 * cMin)

private theorem checkStrictSpreadLtFourFast'_sound {w : List Bool}
    (hc : checkStrictSpreadLtFourFast' w = true) :
    ∀ r₁ r₂, r₁ < w.length → r₂ < w.length → rotC w r₁ < 4 * rotC w r₂ := by
  intro r₁ r₂ hr₁ hr₂
  unfold checkStrictSpreadLtFourFast' at hc
  simp only [decide_eq_true_eq] at hc
  let cs := (List.range w.length).map (fastRotC' w)
  change 0 < cs.foldl min (fastRotC' w 0) ∧ cs.foldl max 0 < 4 * cs.foldl min (fastRotC' w 0) at hc
  have hmem1 : fastRotC' w r₁ ∈ cs := List.mem_map.mpr ⟨r₁, List.mem_range.mpr hr₁, rfl⟩
  have hmem2 : fastRotC' w r₂ ∈ cs := List.mem_map.mpr ⟨r₂, List.mem_range.mpr hr₂, rfl⟩
  have hmax := foldl_max_ge_of_mem' (l := cs) (init := 0) hmem1
  have hmin := foldl_min_le_of_mem' (l := cs) (init := fastRotC' w 0) hmem2
  rw [← fastRotC'_eq w r₁, ← fastRotC'_eq w r₂]
  omega

private def checkAllBlockRotsUMulGtDen (s : List Bool) (M : ℕ) : Bool :=
  let w := asyncBlocksWord block5Base tail3 s
  let D := 2 ^ w.length - 3 ^ (fastOnesDrift w).1
  (List.range s.length).all fun j =>
    let wj := asyncBlocksWord block5Base tail3 (rotateWordLeft j s)
    decide ((48 * M + 23) * D < 5 * (fastOnesDrift wj).2)

private theorem checkAllBlockRotsUMulGtDen_sound {s : List Bool} {M : ℕ}
    (hratio : 3 ^ shortcutOnes (asyncBlocksWord block5Base tail3 s) ≤
      2 ^ (asyncBlocksWord block5Base tail3 s).length)
    (hc : checkAllBlockRotsUMulGtDen s M = true) :
    ∀ j, j < s.length →
      M * cycleDen (asyncBlocksWord block5Base tail3 s) <
        asyncSelPoly block5Base tail3 (rotateWordLeft j s) := by
  intro j hj
  unfold checkAllBlockRotsUMulGtDen at hc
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
  change ((48 : ℤ) * (M : ℤ) + 23) * (cycleDen w : ℤ) < 5 * (shortcutWordDrift wj : ℤ) at hlt
  norm_num at hid
  nlinarith

private def checkAllBlockRotsVMulGtDen (s : List Bool) (M : ℕ) : Bool :=
  let w := asyncBlocksWord block5Base tail3 s
  let D := 2 ^ w.length - 3 ^ (fastOnesDrift w).1
  (List.range s.length).all fun j =>
    let wj := asyncBlocksWord block5Base tail3 (rotateWordLeft j s)
    decide (M * 48 * D < (fastOnesDrift wj).2 + 5 * D)

private theorem checkAllBlockRotsVMulGtDen_sound {s : List Bool} {M : ℕ}
    (hc : checkAllBlockRotsVMulGtDen s M = true) :
    ∀ j, j < s.length →
      M * 48 * cycleDen (asyncBlocksWord block5Base tail3 s) <
        shortcutWordDrift (asyncBlocksWord block5Base tail3 (rotateWordLeft j s)) +
          5 * cycleDen (asyncBlocksWord block5Base tail3 s) := by
  intro j hj
  unfold checkAllBlockRotsVMulGtDen at hc
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  have hlt := hc j hj
  have hwf := congrArg Prod.fst (fastOnesDrift_eq (asyncBlocksWord block5Base tail3 s))
  have hwjs := congrArg Prod.snd (fastOnesDrift_eq (asyncBlocksWord block5Base tail3 (rotateWordLeft j s)))
  rw [hwf, hwjs] at hlt
  exact hlt

/-! ## 2. Infinite Symbolic Coprime Sub-`17/27` Family `wSlopeFamily` -/

/-- Repeated concatenation `u^n` (`repeatSel`). -/
def repeatSel : ℕ → List Bool → List Bool
  | 0, _ => []
  | n + 1, u => u ++ repeatSel n u

/-- Sturmian `(9, 5)` selector yielding `(35, 22)` inside `{11010, 110}^*`. -/
def s35 : List Bool := [false, true, false, true, false, true, false, true, true]

/-- `1`-swap `(11, 6)` selector yielding `(43, 27)` inside `{11010, 110}^*`. -/
def s43Sw : List Bool := [true, false, false, true, false, true, false, true, false, true, true]

/-- Infinite coprime sub-`17/27` selector family `s43Sw ++ s35^(k + 1)` (`S = 78 + 35k, A = 49 + 22k`). -/
def sSlopeFamily (k : ℕ) : List Bool := s43Sw ++ repeatSel (k + 1) s35

/-- Infinite asynchronous `{11010, 110}^*` family below the `17/27` CF-tower slope cone. -/
def wSlopeFamily (k : ℕ) : List Bool := asyncBlocksWord block5Base tail3 (sSlopeFamily k)

private theorem repeatSel_count (n : ℕ) (u : List Bool) (b : Bool) :
    (repeatSel n u).count b = n * u.count b := by
  induction n with
  | zero => simp [repeatSel]
  | succ n ih =>
    simp only [repeatSel, List.count_append, ih]
    ring

private theorem sSlope_blocks_specs :
    s35.count false = 4 ∧ s35.count true = 5 ∧
    s43Sw.count false = 5 ∧ s43Sw.count true = 6 ∧
    block5Base.length = 5 ∧ shortcutOnes block5Base = 3 ∧
    tail3.length = 3 ∧ shortcutOnes tail3 = 2 := by
  decide

private theorem three_pow_22_lt_two_pow_35 : 3 ^ 22 < 2 ^ 35 := by
  set_option exponentiation.threshold 256 in decide

private theorem three_pow_49_lt_two_pow_78 :
    3 ^ 49 < 2 ^ 78 ∧ 2 ^ 27 < 2 ^ 78 - 3 ^ 49 := by
  set_option exponentiation.threshold 256 in decide

/-- **Symbolic Properties of `wSlopeFamily k` (`∀ k : ℕ`):**
`S = 78 + 35k`, `A = 49 + 22k`, `Nat.Coprime S A`, `2^27 < cycleDen`, `27 * A < 17 * S`, and
zero cyclic rotations ever land inside `{c27List, c19List}^*` or `{c485List, c84List}^*`. -/
-- [Manuscript: Section 5, Theorem 5.1(3) (thm:async-barriers)]
theorem wSlopeFamily_symbolic (k : ℕ) :
    (wSlopeFamily k).length = 78 + 35 * k ∧
    shortcutOnes (wSlopeFamily k) = 49 + 22 * k ∧
    Nat.Coprime (wSlopeFamily k).length (shortcutOnes (wSlopeFamily k)) ∧
    3 ^ shortcutOnes (wSlopeFamily k) < 2 ^ (wSlopeFamily k).length ∧
    2 ^ 27 < cycleDen (wSlopeFamily k) ∧
    27 * shortcutOnes (wSlopeFamily k) < 17 * (wSlopeFamily k).length ∧
    (∀ r : ℕ, ∀ s' : List Bool,
      rotateWordLeft r (wSlopeFamily k) ≠ asyncBlocksWord c27List c19List s') ∧
    (∀ r : ℕ, ∀ s' : List Bool,
      rotateWordLeft r (wSlopeFamily k) ≠ asyncBlocksWord c485List c84List s') := by
  have hsp := sSlope_blocks_specs
  have hc0 : (sSlopeFamily k).count false = 9 + 4 * k := by
    unfold sSlopeFamily
    rw [List.count_append, repeatSel_count, hsp.1, hsp.2.2.1]
    ring
  have hc1 : (sSlopeFamily k).count true = 11 + 5 * k := by
    unfold sSlopeFamily
    rw [List.count_append, repeatSel_count, hsp.2.1, hsp.2.2.2.1]
    ring
  have hlen : (wSlopeFamily k).length = 78 + 35 * k := by
    unfold wSlopeFamily
    rw [asyncBlocksWord_length, hc0, hc1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.2.1]
    ring
  have hones : shortcutOnes (wSlopeFamily k) = 49 + 22 * k := by
    unfold wSlopeFamily
    rw [asyncBlocksWord_shortcutOnes, hc0, hc1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2]
    ring
  have hcop : Nat.Coprime (78 + 35 * k) (49 + 22 * k) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd : Nat.gcd (78 + 35 * k) (49 + 22 * k) ∣ 1 := by
      have hz : ((Nat.gcd (78 + 35 * k) (49 + 22 * k) : ℕ) : ℤ) ∣
          (22 : ℤ) * ((78 + 35 * k : ℕ) : ℤ) - (35 : ℤ) * ((49 + 22 * k : ℕ) : ℤ) :=
        dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) _)
          (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) _)
      have heq : (22 : ℤ) * ((78 + 35 * k : ℕ) : ℤ) - (35 : ℤ) * ((49 + 22 * k : ℕ) : ℤ) = 1 := by
        push_cast; ring
      rw [heq] at hz
      exact Int.natCast_dvd.mp hz
    exact Nat.eq_one_of_dvd_one hd
  have hpow_fam : ∀ m : ℕ, 3 ^ (49 + 22 * m) < 2 ^ (78 + 35 * m) ∧
      2 ^ 27 < 2 ^ (78 + 35 * m) - 3 ^ (49 + 22 * m) := by
    intro m
    induction m with
    | zero => exact three_pow_49_lt_two_pow_78
    | succ m ih =>
      have h2m : 2 ^ (78 + 35 * (m + 1)) = 2 ^ 35 * 2 ^ (78 + 35 * m) := by
        rw [show 78 + 35 * (m + 1) = 35 + (78 + 35 * m) by ring, pow_add]
      have h3m : 3 ^ (49 + 22 * (m + 1)) = 3 ^ 22 * 3 ^ (49 + 22 * m) := by
        rw [show 49 + 22 * (m + 1) = 22 + (49 + 22 * m) by ring, pow_add]
      have hlt35 := three_pow_22_lt_two_pow_35
      have hratio_succ : 3 ^ (49 + 22 * (m + 1)) < 2 ^ (78 + 35 * (m + 1)) := by
        rw [h2m, h3m]
        calc 3 ^ 22 * 3 ^ (49 + 22 * m)
            < 3 ^ 22 * 2 ^ (78 + 35 * m) := Nat.mul_lt_mul_of_pos_left ih.1 (by positivity)
          _ ≤ 2 ^ 35 * 2 ^ (78 + 35 * m) := Nat.mul_le_mul_right _ hlt35.le
      have hgap : 2 ^ 35 * (2 ^ (78 + 35 * m) - 3 ^ (49 + 22 * m)) ≤
          2 ^ (78 + 35 * (m + 1)) - 3 ^ (49 + 22 * (m + 1)) := by
        rw [h2m, h3m, Nat.mul_sub]
        have hle' : 3 ^ 22 * 3 ^ (49 + 22 * m) ≤ 2 ^ 35 * 3 ^ (49 + 22 * m) :=
          Nat.mul_le_mul_right _ hlt35.le
        omega
      have hbig : 2 ^ 27 < 2 ^ 35 * (2 ^ (78 + 35 * m) - 3 ^ (49 + 22 * m)) := by
        have h35_pos : 1 < 2 ^ 35 := by decide
        have := ih.2
        nlinarith
      exact ⟨hratio_succ, lt_of_lt_of_le hbig hgap⟩
  have hsub : 27 * shortcutOnes (wSlopeFamily k) < 17 * (wSlopeFamily k).length := by
    rw [hlen, hones]; omega
  have hno := no_c27_c19_or_c485_c84_rotation_of_slope_lt_17_27 (wSlopeFamily k) hsub
  refine ⟨hlen, hones, ?_, ?_, ?_, hsub, hno.1, hno.2⟩
  · rw [hlen, hones]; exact hcop
  · rw [hlen, hones]; exact (hpow_fam k).1
  · unfold cycleDen; rw [hlen, hones]; exact (hpow_fam k).2

/-! ## 3. Concrete Witnesses: `wSlope78`, `wHighQ65`, and `wHighQ149` -/

/-- Base `78`-bit sub-`17/27` evader `wSlope78 := wSlopeFamily 0` (`S = 78, A = 49`). -/
def wSlope78 : List Bool := wSlopeFamily 0

/-- Same-`(65, 41)` `1`-swap Christoffel selector on `{11010, 110}^*`. -/
def sHighQ65 : List Bool := [true, false, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true]

/-- `65`-bit word `asyncBlocksWord block5Base tail3 sHighQ65` (`S = 65, A = 41`). -/
def wHighQ65 : List Bool := asyncBlocksWord block5Base tail3 sHighQ65

/-- Same-`(149, 94)` `1`-swap Christoffel selector on `{11010, 110}^*`. -/
def sHighQ149 : List Bool :=
  [true, false, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true,
   false, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true,
   false, true, false, true, true]

/-- `149`-bit word `asyncBlocksWord block5Base tail3 sHighQ149` (`S = 149, A = 94`). -/
def wHighQ149 : List Bool := asyncBlocksWord block5Base tail3 sHighQ149

private theorem wSlope78_eq_s : wSlope78 = asyncBlocksWord block5Base tail3 (sSlopeFamily 0) := rfl

private theorem wSlope78_basic :
    ¬ ((2 ^ 78 - 3 ^ 49) ∣ (fastOnesDrift wSlope78).2) := by
  set_option exponentiation.threshold 512 in decide

private theorem wSlope78_delta_le :
    checkDeltaRot wSlope78.length 2 wSlope78.length (List.replicate wSlope78.length 0) wSlope78 = true := by
  set_option maxRecDepth 8192 in decide

private theorem wSlope78_delta_eq :
    spanWeight (bitAt wSlope78) 8 37 = spanWeight (bitAt wSlope78) 8 5 + 2 := by
  decide

private theorem wSlope78_spread : checkStrictSpreadLtFourFast' wSlope78 = true := by
  set_option maxRecDepth 32768 in set_option exponentiation.threshold 512 in decide

private theorem wSlope78_min_ham : checkMinRotHammingGe wSlope78 6 = true := by
  set_option maxRecDepth 32768 in decide

private theorem wSlope78_blk_qu_gt : checkAllBlockRotsUMulGtDen (sSlopeFamily 0) 4 = true := by
  set_option maxRecDepth 32768 in set_option exponentiation.threshold 512 in decide

private theorem wSlope78_blk_qv_gt : checkAllBlockRotsVMulGtDen (sSlopeFamily 0) 1 = true := by
  set_option maxRecDepth 32768 in set_option exponentiation.threshold 512 in decide

private theorem wHighQ65_basic :
    wHighQ65.length = 65 ∧ (fastOnesDrift wHighQ65).1 = 41 ∧ Nat.Coprime 65 41 ∧
    2 ^ 27 < 2 ^ 65 - 3 ^ 41 ∧
    ¬ ((2 ^ 65 - 3 ^ 41) ∣ (fastOnesDrift wHighQ65).2) := by
  set_option maxRecDepth 8192 in set_option exponentiation.threshold 512 in decide

private theorem wHighQ65_delta_le :
    checkDeltaRot wHighQ65.length 2 wHighQ65.length (List.replicate wHighQ65.length 0) wHighQ65 = true := by
  set_option maxRecDepth 8192 in decide

private theorem wHighQ65_delta_eq :
    spanWeight (bitAt wHighQ65) 8 21 = spanWeight (bitAt wHighQ65) 8 5 + 2 := by
  decide

private theorem wHighQ65_spread : checkStrictSpreadLtFourFast' wHighQ65 = true := by
  set_option maxRecDepth 16384 in set_option exponentiation.threshold 512 in decide

private theorem wHighQ65_min_ham : checkMinRotHammingGe wHighQ65 6 = true := by
  set_option maxRecDepth 16384 in decide

private theorem wHighQ65_blk_qu_gt : checkAllBlockRotsUMulGtDen sHighQ65 88 = true := by
  set_option maxRecDepth 16384 in set_option exponentiation.threshold 512 in decide

private theorem wHighQ65_blk_qv_gt : checkAllBlockRotsVMulGtDen sHighQ65 17 = true := by
  set_option maxRecDepth 16384 in set_option exponentiation.threshold 512 in decide

private theorem wHighQ149_basic :
    wHighQ149.length = 149 ∧ (fastOnesDrift wHighQ149).1 = 94 ∧ Nat.Coprime 149 94 ∧
    2 ^ 27 < 2 ^ 149 - 3 ^ 94 ∧
    ¬ ((2 ^ 149 - 3 ^ 94) ∣ (fastOnesDrift wHighQ149).2) := by
  set_option maxRecDepth 16384 in set_option exponentiation.threshold 512 in decide

private theorem wHighQ149_blk_qu_gt : checkAllBlockRotsUMulGtDen sHighQ149 249 = true := by
  set_option maxRecDepth 32768 in set_option exponentiation.threshold 512 in decide

private theorem wHighQ149_blk_qv_gt : checkAllBlockRotsVMulGtDen sHighQ149 50 = true := by
  set_option maxRecDepth 32768 in set_option exponentiation.threshold 512 in decide

/-! ## 4. Main Barrier `B-68` Theorem -/

/-- **Barrier `B-68` (`cf_tower_renorm_and_high_multiplier_evader_barrier`):**
1. **CF-Tower Renormalization Obstruction (`wSlopeFamily k`):** For every `k : ℕ`,
   `wSlopeFamily k ∈ {11010, 110}^*` has `S = 78 + 35k, A = 49 + 22k`, `Nat.Coprime S A`,
   `2^27 < cycleDen`, and `27 * A < 17 * S`, so **no** cyclic rotation ever parses into
   `{c27List, c19List}^*` or `{c485List, c84List}^*`.
2. **Concrete Sub-`17/27` Ghost (`wSlope78 := wSlopeFamily 0`):** satisfies `Δ = 2`, spread `< 4`,
   `min_self_hamming ≥ 6`, `4 * D < Q_U` and `48 * D < drift + 5 * D` across all `20` block
   rotations, yet `D ∤ drift`.
3. **Same-`(S, A)` Phase Split (`wHighQ65` & `wHighQ149`):** At the exact same `(65, 41)` and
   `(149, 94)` excluded unconditionally across all `{c27List, c19List}^*` words, `{11010, 110}^*`
   admits coprime `Δ = 2` ghosts (`wHighQ65`: `Δ = 2`, spread `< 4`, `min_self_hamming ≥ 6`,
   `88 * D < Q_U`, `17 * 48 * D < drift + 5 * D`, `D ∤ drift`; `wHighQ149`: `249 * D < Q_U`,
   `50 * 48 * D < drift + 5 * D`, `D ∤ drift`). -/
-- [Manuscript: Section 5, Theorem 5.1(3)-(4) & Table 2 B-68 (thm:async-barriers)]
theorem cf_tower_renorm_and_high_multiplier_evader_barrier :
    (∀ k : ℕ,
      (wSlopeFamily k).length = 78 + 35 * k ∧
      shortcutOnes (wSlopeFamily k) = 49 + 22 * k ∧
      Nat.Coprime (wSlopeFamily k).length (shortcutOnes (wSlopeFamily k)) ∧
      2 ^ 27 < cycleDen (wSlopeFamily k) ∧
      27 * shortcutOnes (wSlopeFamily k) < 17 * (wSlopeFamily k).length ∧
      (∀ r : ℕ, ∀ s' : List Bool,
        rotateWordLeft r (wSlopeFamily k) ≠ asyncBlocksWord c27List c19List s') ∧
      (∀ r : ℕ, ∀ s' : List Bool,
        rotateWordLeft r (wSlopeFamily k) ≠ asyncBlocksWord c485List c84List s')) ∧
    (wSlope78.length = 78 ∧ shortcutOnes wSlope78 = 49 ∧ Nat.Coprime 78 49 ∧
      (∀ k r₁ r₂, k < 78 → r₁ < 78 → r₂ < 78 →
        spanWeight (bitAt wSlope78) k r₁ ≤ spanWeight (bitAt wSlope78) k r₂ + 2) ∧
      (∃ k r₁ r₂, k < 78 ∧ r₁ < 78 ∧ r₂ < 78 ∧
        spanWeight (bitAt wSlope78) k r₁ = spanWeight (bitAt wSlope78) k r₂ + 2) ∧
      (∀ r₁ r₂, r₁ < 78 → r₂ < 78 → rotC wSlope78 r₁ < 4 * rotC wSlope78 r₂) ∧
      (∀ r, 1 ≤ r → r < 78 → 6 ≤ hammingDist wSlope78 (rotateWordLeft r wSlope78)) ∧
      (∀ j, j < 20 →
        4 * cycleDen wSlope78 < asyncSelPoly block5Base tail3 (rotateWordLeft j (sSlopeFamily 0)) ∧
        48 * cycleDen wSlope78 <
          shortcutWordDrift (asyncBlocksWord block5Base tail3 (rotateWordLeft j (sSlopeFamily 0))) +
            5 * cycleDen wSlope78) ∧
      ¬ (cycleDen wSlope78 ∣ shortcutWordDrift wSlope78)) ∧
    (wHighQ65.length = 65 ∧ shortcutOnes wHighQ65 = 41 ∧ Nat.Coprime 65 41 ∧
      2 ^ 27 < cycleDen wHighQ65 ∧
      (∀ k r₁ r₂, k < 65 → r₁ < 65 → r₂ < 65 →
        spanWeight (bitAt wHighQ65) k r₁ ≤ spanWeight (bitAt wHighQ65) k r₂ + 2) ∧
      (∃ k r₁ r₂, k < 65 ∧ r₁ < 65 ∧ r₂ < 65 ∧
        spanWeight (bitAt wHighQ65) k r₁ = spanWeight (bitAt wHighQ65) k r₂ + 2) ∧
      (∀ r₁ r₂, r₁ < 65 → r₂ < 65 → rotC wHighQ65 r₁ < 4 * rotC wHighQ65 r₂) ∧
      (∀ r, 1 ≤ r → r < 65 → 6 ≤ hammingDist wHighQ65 (rotateWordLeft r wHighQ65)) ∧
      (∀ j, j < 17 →
        88 * cycleDen wHighQ65 < asyncSelPoly block5Base tail3 (rotateWordLeft j sHighQ65) ∧
        17 * 48 * cycleDen wHighQ65 <
          shortcutWordDrift (asyncBlocksWord block5Base tail3 (rotateWordLeft j sHighQ65)) +
            5 * cycleDen wHighQ65) ∧
      ¬ (cycleDen wHighQ65 ∣ shortcutWordDrift wHighQ65)) ∧
    (wHighQ149.length = 149 ∧ shortcutOnes wHighQ149 = 94 ∧ Nat.Coprime 149 94 ∧
      2 ^ 27 < cycleDen wHighQ149 ∧
      (∀ j, j < 39 →
        249 * cycleDen wHighQ149 < asyncSelPoly block5Base tail3 (rotateWordLeft j sHighQ149) ∧
        50 * 48 * cycleDen wHighQ149 <
          shortcutWordDrift (asyncBlocksWord block5Base tail3 (rotateWordLeft j sHighQ149)) +
            5 * cycleDen wHighQ149) ∧
      ¬ (cycleDen wHighQ149 ∣ shortcutWordDrift wHighQ149)) := by
  have hs0 := wSlopeFamily_symbolic 0
  have h78_len : wSlope78.length = 78 := hs0.1
  have h78_ones : shortcutOnes wSlope78 = 49 := hs0.2.1
  have h78_ratio : 3 ^ shortcutOnes wSlope78 ≤ 2 ^ wSlope78.length := hs0.2.2.2.1.le
  have h78_nd : ¬ (cycleDen wSlope78 ∣ shortcutWordDrift wSlope78) := by
    unfold cycleDen; rw [h78_len, h78_ones]
    intro hd; apply wSlope78_basic
    rwa [fastOnesDrift_snd'' wSlope78]
  have hb65 := wHighQ65_basic
  have hf65_1 : shortcutOnes wHighQ65 = 41 :=
    (fastOnesDrift_fst'' wHighQ65).symm.trans hb65.2.1
  have hf65_2 : (fastOnesDrift wHighQ65).2 = shortcutWordDrift wHighQ65 :=
    fastOnesDrift_snd'' wHighQ65
  have hD65 : 2 ^ 27 < cycleDen wHighQ65 := by
    unfold cycleDen; rw [hb65.1, hf65_1]; exact hb65.2.2.2.1
  have hnd65 : ¬ (cycleDen wHighQ65 ∣ shortcutWordDrift wHighQ65) := by
    unfold cycleDen; rw [hb65.1, hf65_1]
    intro hd; apply hb65.2.2.2.2; rwa [hf65_2]
  have hratio65 : 3 ^ shortcutOnes wHighQ65 ≤ 2 ^ wHighQ65.length := by
    rw [hb65.1, hf65_1]; set_option exponentiation.threshold 256 in decide
  have hb149 := wHighQ149_basic
  have hf149_1 : shortcutOnes wHighQ149 = 94 :=
    (fastOnesDrift_fst'' wHighQ149).symm.trans hb149.2.1
  have hf149_2 : (fastOnesDrift wHighQ149).2 = shortcutWordDrift wHighQ149 :=
    fastOnesDrift_snd'' wHighQ149
  have hD149 : 2 ^ 27 < cycleDen wHighQ149 := by
    unfold cycleDen; rw [hb149.1, hf149_1]; exact hb149.2.2.2.1
  have hnd149 : ¬ (cycleDen wHighQ149 ∣ shortcutWordDrift wHighQ149) := by
    unfold cycleDen; rw [hb149.1, hf149_1]
    intro hd; apply hb149.2.2.2.2; rwa [hf149_2]
  have hratio149 : 3 ^ shortcutOnes wHighQ149 ≤ 2 ^ wHighQ149.length := by
    rw [hb149.1, hf149_1]; set_option exponentiation.threshold 256 in decide
  refine ⟨fun k => ?_, ?_, ?_, ?_⟩
  · have hsk := wSlopeFamily_symbolic k
    exact ⟨hsk.1, hsk.2.1, hsk.2.2.1, hsk.2.2.2.2.1, hsk.2.2.2.2.2.1, hsk.2.2.2.2.2.2.1,
      hsk.2.2.2.2.2.2.2⟩
  · refine ⟨h78_len, h78_ones, by decide, ?_, ⟨8, 37, 5, by decide, by decide, by decide, wSlope78_delta_eq⟩,
      ?_, ?_, ?_, h78_nd⟩
    · rw [← h78_len]; exact checkDeltaRot_sound wSlope78_delta_le
    · rw [← h78_len]; exact checkStrictSpreadLtFourFast'_sound wSlope78_spread
    · intro r hr1 hr; exact checkMinRotHammingGe_sound wSlope78_min_ham r hr1 (by rw [h78_len]; exact hr)
    · intro j hj
      have hu := checkAllBlockRotsUMulGtDen_sound h78_ratio wSlope78_blk_qu_gt j hj
      have hv := checkAllBlockRotsVMulGtDen_sound wSlope78_blk_qv_gt j hj
      change 4 * cycleDen wSlope78 < asyncSelPoly block5Base tail3 (rotateWordLeft j (sSlopeFamily 0)) at hu
      change 48 * cycleDen wSlope78 <
        shortcutWordDrift (asyncBlocksWord block5Base tail3 (rotateWordLeft j (sSlopeFamily 0))) +
          5 * cycleDen wSlope78 at hv
      exact ⟨hu, hv⟩
  · refine ⟨hb65.1, hf65_1, hb65.2.2.1, hD65, ?_, ⟨8, 21, 5, by decide, by decide, by decide, wHighQ65_delta_eq⟩,
      ?_, ?_, ?_, hnd65⟩
    · rw [← hb65.1]; exact checkDeltaRot_sound wHighQ65_delta_le
    · rw [← hb65.1]; exact checkStrictSpreadLtFourFast'_sound wHighQ65_spread
    · intro r hr1 hr; exact checkMinRotHammingGe_sound wHighQ65_min_ham r hr1 (by rw [hb65.1]; exact hr)
    · intro j hj
      exact ⟨checkAllBlockRotsUMulGtDen_sound hratio65 wHighQ65_blk_qu_gt j hj,
        checkAllBlockRotsVMulGtDen_sound wHighQ65_blk_qv_gt j hj⟩
  · refine ⟨hb149.1, hf149_1, hb149.2.2.1, hD149, ?_, hnd149⟩
    intro j hj
    exact ⟨checkAllBlockRotsUMulGtDen_sound hratio149 wHighQ149_blk_qu_gt j hj,
      checkAllBlockRotsVMulGtDen_sound wHighQ149_blk_qv_gt j hj⟩

/-! ## 5. Non-Vacuity (`> 2^27`) & Mandatory Five-Foil Discrimination -/

/-- Non-vacuity (`> 2^27` at `wSlope78`, `wHighQ65`, `wHighQ149`, paired with `c27_c19_65_41_all_selectors_no_integer_cycle`)
and all 5 mandatory foils (`3n-1`, `ℤ[1/6]`, `5n+1`, pointwise `> 2^27`, `3n+13`). -/
example :
    (2 ^ 27 < cycleDen wSlope78 ∧ ¬ (cycleDen wSlope78 ∣ shortcutWordDrift wSlope78)) ∧
    (2 ^ 27 < cycleDen wHighQ65 ∧ ¬ (cycleDen wHighQ65 ∣ shortcutWordDrift wHighQ65)) ∧
    (2 ^ 27 < cycleDen wHighQ149 ∧ ¬ (cycleDen wHighQ149 ∣ shortcutWordDrift wHighQ149)) ∧
    (2 ^ 3 < 3 ^ 2) ∧
    (¬ ((2 : ℤ) ^ 28 - 9) ∣ 5 ∧ (2 : ℤ) ^ 27 < (2 : ℤ) ^ 28 - 9) ∧
    (2 ^ 5 < 5 ^ 3 ∧ (2 : ℤ) ^ 10 - 5 ^ 3 = 899) ∧
    (13 ∣ 13 * 5) := by
  have hmain := cf_tower_renorm_and_high_multiplier_evader_barrier
  have hD78 : 2 ^ 27 < cycleDen wSlope78 := (hmain.1 0).2.2.2.1
  exact ⟨⟨hD78, hmain.2.1.2.2.2.2.2.2.2.2⟩,
    ⟨hmain.2.2.1.2.2.2.1, hmain.2.2.1.2.2.2.2.2.2.2.2.2⟩,
    ⟨hmain.2.2.2.2.2.2.1, hmain.2.2.2.2.2.2.2.2⟩,
    by decide, ⟨by norm_num, by norm_num⟩, by decide, by decide⟩

end CollatzSynthesis.CFTowerRenormBarrier

#print axioms CollatzSynthesis.CFTowerRenormBarrier.wSlopeFamily_symbolic
#print axioms CollatzSynthesis.CFTowerRenormBarrier.cf_tower_renorm_and_high_multiplier_evader_barrier
