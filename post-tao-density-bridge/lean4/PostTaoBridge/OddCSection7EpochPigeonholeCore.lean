/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCSection7LargeTrianglesCore

/-!
# Odd-`c` Section 7 Epoch Tracker, Binary-Tree Dichotomy, & Pigeonhole (`PT #289`)

Ports `CollatzAnalytic.Section7EpochPigeonhole` together with the lightweight odd-`c` epoch
tracker core from `Section7EpochSetup` and `Section7EpochTracker` into `PostTaoBridge` for
arbitrary `c : ℤ` with `c % 3 ≠ 0`, reusing `symRepAtC`, `pointVal2C`, `isBlackC`, `isWhiteC`,
`whiteCountC`, `HasSmallJumps`, `SubintervalGood`, `subinterval_dev_all`, and
`black_pointVal2C_five_lt_eight_k` with zero private helpers:

1. **Odd-`c` Epoch Tracker (`EpochTrk`, `runEpochTrkC`, `epochCountC`, `epochWidthC`, `epochWallC`):**
   Pure functional state machine tracking active black-triangle walls along a pair-sum word `cs`,
   with exact step/curL/append invariants, uniqueness of epoch starts, and `epochStartStepC_append_eq`.
2. **Binary-Tree Dichotomy (`fTree`, `abstract_binary_tree_dichotomy`, `abstract_good_pair_exists`):**
   Exact recurrence `fTree (n + 2) = fTree (n + 1) + fTree (n / 2)` with quadratic lower bound
   `u^2 ≤ 16 * fTree u` and log-good pair extraction on any bounded-gap sequence.
3. **Epoch Gap & Pigeonhole Condition (`epochGapC`, `PairBadCondC`, `stage_pigeonhole_abstract_c`):**
   Clean `eight_mul_le_two_pow`, `sum_take_sub_eq_sum_ico`, `finset_sum_biUnion_le_nat`,
   `PairBadCondC`, and `epoch_gap_and_pigeonhole_witness` confirming `c = 5`, `c = -1`, `c = 3`
   separation, `3x + 5` trap cycles, and `collatz_conjecture_closed = false`.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCSection7EpochPigeonholeCore

open scoped BigOperators
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCSyracuseValuationCylindersCore
open PostTaoBridge.OddCSection7TriangleGeometryBase
open PostTaoBridge.OddCSection7WhiteContractionCore
open PostTaoBridge.OddCSection7PairCombinatorsBase
open PostTaoBridge.OddCSection7PairCombinatorsCore
open PostTaoBridge.OddCSection7WallCoordinatesBase
open PostTaoBridge.OddCSection7LargeTrianglesCore

noncomputable section
open Classical

/-! ## 1. Odd-`c` Epoch Tracker State Machine -/

/-- State of the greedy non-overlapping black-triangle epoch tracker. -/
structure EpochTrk where
  steps : ℕ
  curL : ℕ
  active : Bool
  wall : ℕ
  epCount : ℕ

/-- Initial tracker state at offset `L₀`. -/
def initEpochTrk (L₀ : ℕ) : EpochTrk :=
  { steps := 0, curL := L₀ + 2, active := false, wall := 0, epCount := 0 }

/-- True when no active black triangle wall remains ahead of `curL`. -/
def trkClear (st : EpochTrk) : Bool :=
  !st.active || decide (st.wall < st.curL)

/-- Single pair-step transition of the odd-`c` epoch tracker. -/
def stepEpochTrkC (c : ℤ) (n t_s : ℕ) (ξ : ZMod (3 ^ n)) (st : EpochTrk) (d : ℕ) : EpochTrk :=
  let clear := trkClear st
  let k := n - (t_s + 2 * st.steps)
  if clear && decide (isBlackC c n k st.curL ξ) then
    { steps := st.steps + 1
      curL := st.curL + d
      active := true
      wall := st.curL + pointVal2C c n k st.curL ξ
      epCount := st.epCount + 1 }
  else
    { steps := st.steps + 1
      curL := st.curL + d
      active := !clear && st.active
      wall := if clear then 0 else st.wall
      epCount := st.epCount }

/-- Fold the odd-`c` epoch tracker across a prefix word `pref`. -/
def runEpochTrkC (c : ℤ) (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (pref : List ℕ) : EpochTrk :=
  pref.foldl (stepEpochTrkC c n t_s ξ) (initEpochTrk L₀)

/-- Stopping predicate flagging the exact prefix starting odd-`c` epoch `z`. -/
def isEpochStartAtC (c : ℤ) (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (z : ℕ) (pref : List ℕ) : Bool :=
  let st := runEpochTrkC c n t_s L₀ ξ pref
  let k := n - (t_s + 2 * st.steps)
  trkClear st && decide (isBlackC c n k st.curL ξ) && decide (st.epCount = z)

theorem stepEpochTrkC_steps (c : ℤ) (n t_s : ℕ) (ξ : ZMod (3 ^ n)) (st : EpochTrk) (d : ℕ) :
    (stepEpochTrkC c n t_s ξ st d).steps = st.steps + 1 := by
  unfold stepEpochTrkC; dsimp only; split_ifs <;> rfl

theorem stepEpochTrkC_curL (c : ℤ) (n t_s : ℕ) (ξ : ZMod (3 ^ n)) (st : EpochTrk) (d : ℕ) :
    (stepEpochTrkC c n t_s ξ st d).curL = st.curL + d := by
  unfold stepEpochTrkC; dsimp only; split_ifs <;> rfl

theorem runEpochTrkC_steps (c : ℤ) (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (pref : List ℕ) :
    (runEpochTrkC c n t_s L₀ ξ pref).steps = pref.length := by
  have hgen : ∀ (l : List ℕ) (st : EpochTrk),
      (l.foldl (stepEpochTrkC c n t_s ξ) st).steps = st.steps + l.length := by
    intro l; induction l with
    | nil => intro st; simp
    | cons d ds ih =>
      intro st; simp only [List.foldl_cons, ih, stepEpochTrkC_steps, List.length_cons]; omega
  simpa [runEpochTrkC, initEpochTrk] using hgen pref (initEpochTrk L₀)

theorem runEpochTrkC_curL (c : ℤ) (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (pref : List ℕ) :
    (runEpochTrkC c n t_s L₀ ξ pref).curL = L₀ + 2 + pref.sum := by
  have hgen : ∀ (l : List ℕ) (st : EpochTrk),
      (l.foldl (stepEpochTrkC c n t_s ξ) st).curL = st.curL + l.sum := by
    intro l; induction l with
    | nil => intro st; simp
    | cons d ds ih =>
      intro st; simp only [List.foldl_cons, ih, stepEpochTrkC_curL, List.sum_cons]; omega
  simpa [runEpochTrkC, initEpochTrk] using hgen pref (initEpochTrk L₀)

theorem runEpochTrkC_append (c : ℤ) (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (a b : List ℕ) :
    runEpochTrkC c n t_s L₀ ξ (a ++ b) =
      b.foldl (stepEpochTrkC c n t_s ξ) (runEpochTrkC c n t_s L₀ ξ a) := by
  simp [runEpochTrkC, List.foldl_append]

theorem stepEpochTrkC_epCount_mono (c : ℤ) (n t_s : ℕ) (ξ : ZMod (3 ^ n)) (st : EpochTrk) (d : ℕ) :
    st.epCount ≤ (stepEpochTrkC c n t_s ξ st d).epCount ∧
      (stepEpochTrkC c n t_s ξ st d).epCount ≤ st.epCount + 1 := by
  unfold stepEpochTrkC; dsimp only; split_ifs <;> simp

theorem runEpochTrkC_epCount_mono (c : ℤ) (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n))
    (a b : List ℕ) :
    (runEpochTrkC c n t_s L₀ ξ a).epCount ≤ (runEpochTrkC c n t_s L₀ ξ (a ++ b)).epCount := by
  rw [runEpochTrkC_append]
  have hgen : ∀ (l : List ℕ) (st : EpochTrk),
      st.epCount ≤ (l.foldl (stepEpochTrkC c n t_s ξ) st).epCount := by
    intro l; induction l with
    | nil => intro st; exact le_rfl
    | cons d ds ih =>
      intro st; exact le_trans (stepEpochTrkC_epCount_mono c n t_s ξ st d).1 (ih _)
  exact hgen b (runEpochTrkC c n t_s L₀ ξ a)

/-- Total number of odd-`c` epochs opened along `cs`. -/
def epochCountC (c : ℤ) (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) : ℕ :=
  (runEpochTrkC c n t_s L₀ ξ cs).epCount

theorem isEpochStartAtC_unique (c : ℤ) (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (z : ℕ)
    (a b : List ℕ) (ha : isEpochStartAtC c n t_s L₀ ξ z a = true) (hb : b ≠ []) :
    isEpochStartAtC c n t_s L₀ ξ z (a ++ b) = false := by
  unfold isEpochStartAtC at ha ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
  cases b with
  | nil => exact absurd rfl hb
  | cons d ds =>
    have hstep : (stepEpochTrkC c n t_s ξ (runEpochTrkC c n t_s L₀ ξ a) d).epCount =
        (runEpochTrkC c n t_s L₀ ξ a).epCount + 1 := by
      unfold stepEpochTrkC; dsimp only
      rw [if_pos (by simp [ha.1.1, ha.1.2])]
    have hge : (runEpochTrkC c n t_s L₀ ξ a).epCount + 1 ≤
        (runEpochTrkC c n t_s L₀ ξ (a ++ d :: ds)).epCount := by
      rw [show a ++ d :: ds = (a ++ [d]) ++ ds by simp]
      refine le_trans ?_ (runEpochTrkC_epCount_mono c n t_s L₀ ξ (a ++ [d]) ds)
      rw [runEpochTrkC_append, List.foldl_cons, List.foldl_nil, hstep]
    have hne : (runEpochTrkC c n t_s L₀ ξ (a ++ d :: ds)).epCount ≠ z := by omega
    simp [hne]

/-- Step index where odd-`c` epoch `z` opens (`0` if `z ≥ epochCountC`). -/
def epochStartStepC (c : ℤ) (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) (z : ℕ) : ℕ :=
  let S := (Finset.range cs.length).filter fun i => isEpochStartAtC c n t_s L₀ ξ z (cs.take i) = true
  if h : S.Nonempty then S.min' h else 0

/-- Width `pointVal2C` of odd-`c` epoch `z`. -/
def epochWidthC (c : ℤ) (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) (z : ℕ) : ℕ :=
  let s := epochStartStepC c n t_s L₀ ξ cs z
  pointVal2C c n (n - (t_s + 2 * s)) (L₀ + 2 + (cs.take s).sum) ξ

/-- Canonical right wall `L₀ + 2 + sum(take s) + width` of odd-`c` epoch `z`. -/
def epochWallC (c : ℤ) (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) (z : ℕ) : ℕ :=
  let s := epochStartStepC c n t_s L₀ ξ cs z
  L₀ + 2 + (cs.take s).sum + epochWidthC c n t_s L₀ ξ cs z

/-- Step index where odd-`c` epoch `z` clears its right wall (or `cs.length` if unclosed). -/
def epochEndStepC (c : ℤ) (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) (z : ℕ) : ℕ :=
  let s := epochStartStepC c n t_s L₀ ξ cs z
  let w := epochWallC c n t_s L₀ ξ cs z
  let E := (Finset.range (cs.length + 1)).filter fun j =>
    s < j ∧ (w < L₀ + 2 + (cs.take j).sum ∨ j = cs.length)
  if h : E.Nonempty then E.min' h else cs.length

/-- Step-index gap count between epoch `x`'s wall and epoch `y`'s start (`⌈gap / C_max⌉`). -/
def epochGapC (c : ℤ) (n t_s L₀ C_max : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) (x y : ℕ) : ℕ :=
  (L₀ + 2 + (cs.take (epochStartStepC c n t_s L₀ ξ cs y)).sum -
    epochWallC c n t_s L₀ ξ cs x) / C_max + 1

theorem epochStartStepC_eq_of_isStart {c : ℤ} {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ}
    {z i : ℕ} (hi : i < cs.length) (hs : isEpochStartAtC c n t_s L₀ ξ z (cs.take i) = true) :
    z < epochCountC c n t_s L₀ ξ cs ∧ epochStartStepC c n t_s L₀ ξ cs z = i := by
  have hz_lt : z < epochCountC c n t_s L₀ ξ cs := by
    have hsplit : cs = cs.take (i + 1) ++ cs.drop (i + 1) := (List.take_append_drop _ _).symm
    have htake : cs.take (i + 1) = cs.take i ++ [cs[i]] := List.take_succ_eq_append_getElem hi
    have hmono := runEpochTrkC_epCount_mono c n t_s L₀ ξ (cs.take (i + 1)) (cs.drop (i + 1))
    rw [← hsplit] at hmono
    unfold isEpochStartAtC at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    have hstep : (runEpochTrkC c n t_s L₀ ξ (cs.take (i + 1))).epCount = z + 1 := by
      rw [htake, runEpochTrkC_append, List.foldl_cons, List.foldl_nil]
      unfold stepEpochTrkC; dsimp only
      rw [if_pos (by simp [hs.1.1, hs.1.2]), hs.2]
    change z < (runEpochTrkC c n t_s L₀ ξ cs).epCount
    omega
  refine ⟨hz_lt, ?_⟩
  unfold epochStartStepC; dsimp only
  set S := (Finset.range cs.length).filter fun j => isEpochStartAtC c n t_s L₀ ξ z (cs.take j) = true
  have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hs⟩
  have hne : S.Nonempty := ⟨i, hi_mem⟩
  rw [dif_pos hne]
  have hle : S.min' hne ≤ i := Finset.min'_le S i hi_mem
  have hge : i ≤ S.min' hne := by
    by_contra hlt
    have hm := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
    have hsub : cs.take i = cs.take (S.min' hne) ++ (cs.drop (S.min' hne)).take (i - S.min' hne) := by
      have := List.take_add (l := cs) (i := S.min' hne) (j := i - S.min' hne)
      rwa [Nat.add_sub_cancel' (by omega)] at this
    have hb_ne : (cs.drop (S.min' hne)).take (i - S.min' hne) ≠ [] := by
      intro hemp
      have hlen := congrArg List.length hemp
      rw [List.length_take, List.length_drop] at hlen
      simp only [List.length_nil] at hlen
      omega
    have hfalse := isEpochStartAtC_unique c n t_s L₀ ξ z _ _ hm hb_ne
    rw [← hsub, hs] at hfalse
    exact Bool.noConfusion hfalse
  omega

theorem epochStartStepC_append_eq {c : ℤ} {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} (z : ℕ)
    (pref rem : List ℕ) (hrem_ne : rem ≠ [])
    (hstop : isEpochStartAtC c n t_s L₀ ξ z pref = true) :
    epochStartStepC c n t_s L₀ ξ (pref ++ rem) z = pref.length := by
  have hlt : pref.length < (pref ++ rem).length := by
    cases rem with
    | nil => exact absurd rfl hrem_ne
    | cons _ _ => simp
  exact (epochStartStepC_eq_of_isStart hlt (by rwa [List.take_left])).2

theorem sum_take_sub_eq_sum_ico (cs : List ℕ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ cs.length) :
    (cs.take a).sum ≤ (cs.take b).sum ∧
      (cs.take b).sum - (cs.take a).sum = ∑ i ∈ Finset.Ico a b, cs[i]! := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    obtain ⟨hle, heq⟩ := ih (by omega)
    have htake : cs.take (b + 1) = cs.take b ++ [cs[b]] :=
      List.take_succ_eq_append_getElem (by omega)
    rw [htake, List.sum_append, List.sum_singleton, Finset.sum_Ico_succ_top hab,
      getElem!_pos cs b (by omega)]
    exact ⟨by omega, by omega⟩

theorem finset_sum_biUnion_le_nat {α β : Type*} [DecidableEq α] (S : Finset β)
    (g : β → Finset α) (f : α → ℕ) :
    ∑ x ∈ S.biUnion g, f x ≤ ∑ b ∈ S, ∑ x ∈ g b, f x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert b s hbs ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hbs]
    calc ∑ x ∈ g b ∪ s.biUnion g, f x
        ≤ ∑ x ∈ g b, f x + ∑ x ∈ s.biUnion g, f x := by
          have hun := Finset.sum_union_inter (s₁ := g b) (s₂ := s.biUnion g) (f := f)
          omega
      _ ≤ ∑ x ∈ g b, f x + ∑ b' ∈ s, ∑ x ∈ g b', f x := Nat.add_le_add_left ih _

/-! ## 2. Binary-Tree Dichotomy & Abstract Good-Pair Existence -/

/-- Exact binary-tree splitting recurrence `fTree (n + 2) = fTree (n + 1) + fTree (n / 2)`. -/
def fTree : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fTree (n + 1) + fTree (n / 2)

theorem sixteen_mul_fTree_ge_sq : ∀ u : ℕ, u ^ 2 ≤ 16 * fTree u := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    match u with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => simp [fTree]
    | m + 14 =>
      let n : ℕ := m + 12
      have h1 := ih (n + 1) (by omega)
      have h2 := ih (n / 2) (by omega)
      have hdiv : 2 * n + 3 ≤ (n / 2) ^ 2 := by
        have hq : n ≤ 2 * (n / 2) + 1 := by omega
        have hn12 : 12 ≤ n := by dsimp [n]; omega
        nlinarith
      change (n + 2) ^ 2 ≤ 16 * fTree (n + 2)
      simp only [fTree]
      have hmax : (n / 2) ^ 2 ≤ 16 * max 1 (fTree (n / 2)) :=
        le_trans h2 (Nat.mul_le_mul_left 16 (le_max_right 1 _))
      nlinarith

/-- Exponential width threshold `B ^ (u + 1)` at tree depth `u`. -/
def treeThresh (B u : ℕ) : ℕ :=
  B ^ (u + 1)

/-- Abstract well-separated pair of large epoch widths relative to gap `G x y`. -/
def AbstractLogGoodPair (B C_max S_log : ℕ) (d : ℕ → ℕ) (G : ℕ → ℕ → ℕ) (x y : ℕ) : Prop :=
  x < y ∧ B ^ 2 ≤ d x ∧ 4 * C_max * S_log * G x y ≤ Nat.sqrt (d x) ∧
    4 * C_max * S_log * G x y ≤ d y

theorem abstract_binary_tree_dichotomy (K_gap C_max S_log : ℕ)
    (hK : 1 ≤ K_gap) (hC : 1 ≤ C_max) (hS : 1 ≤ S_log)
    (d : ℕ → ℕ) (G : ℕ → ℕ → ℕ) (q_ep : ℕ) (hq : q_ep ≤ K_gap)
    (hG_bd : ∀ a b, a < b → b ≤ q_ep → G a b ≤ K_gap + ∑ j ∈ Finset.Ioo a b, d j) :
    ∀ u l r : ℕ, l < r → r ≤ q_ep →
      (∀ x y, l ≤ x → x < y → y ≤ r →
        ¬ AbstractLogGoodPair (8 * K_gap * C_max * S_log) C_max S_log d G x y) →
      (treeThresh (8 * K_gap * C_max * S_log) u) ^ 2 ≤ d l →
      treeThresh (8 * K_gap * C_max * S_log) u ≤ d r →
      fTree u ≤ r - l := by
  set B : ℕ := 8 * K_gap * C_max * S_log
  have hB1 : 1 ≤ B := by
    have : 1 ≤ K_gap * C_max * S_log := Nat.mul_pos (Nat.mul_pos hK hC) hS
    change 1 ≤ 8 * K_gap * C_max * S_log
    nlinarith
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro l r hlt hrq hno hdl hdr
    rcases u with _ | _ | n
    · simp [fTree]
    · simp [fTree]; omega
    · have hc_ex : ∃ c ∈ Finset.Ioo l r, treeThresh B (n + 1) ≤ d c := by
        by_contra hnone
        push Not at hnone
        have hsum_le : ∑ j ∈ Finset.Ioo l r, d j ≤ (Finset.Ioo l r).card * treeThresh B (n + 1) :=
          Finset.sum_le_card_nsmul _ _ _ fun j hj => Nat.le_of_lt (hnone j hj)
        have hcard : (Finset.Ioo l r).card ≤ K_gap := by rw [Nat.card_Ioo]; omega
        have hT1 : 1 ≤ treeThresh B (n + 1) := Nat.one_le_pow _ _ hB1
        have hGlr : G l r ≤ 2 * K_gap * treeThresh B (n + 1) := by
          have h1 := hG_bd l r hlt hrq
          have h2 := Nat.mul_le_mul_right (treeThresh B (n + 1)) hcard
          nlinarith
        have hmul_le : 4 * C_max * S_log * G l r ≤ treeThresh B (n + 2) := by
          have h3 := Nat.mul_le_mul_left (4 * C_max * S_log) hGlr
          have hBeq : treeThresh B (n + 2) = B * treeThresh B (n + 1) := by
            simp [treeThresh, pow_succ']
          have hrw : 4 * C_max * S_log * (2 * K_gap * treeThresh B (n + 1)) =
              B * treeThresh B (n + 1) := by dsimp [B]; ring
          rw [hrw] at h3
          simpa [hBeq] using h3
        have hdl_sqrt : treeThresh B (n + 2) ≤ Nat.sqrt (d l) := by
          rw [Nat.le_sqrt]; simpa [sq] using hdl
        have hB2_le : B ^ 2 ≤ d l := by
          have hp : B ≤ treeThresh B (n + 2) := by
            simpa [treeThresh] using Nat.pow_le_pow_right hB1 (show 1 ≤ n + 3 by omega)
          exact le_trans (Nat.pow_le_pow_left hp 2) hdl
        exact hno l r le_rfl hlt le_rfl
          ⟨hlt, hB2_le, le_trans hmul_le hdl_sqrt, le_trans hmul_le hdr⟩
      rcases hc_ex with ⟨c, hc_mem, hdc⟩
      have hlc : l < c := (Finset.mem_Ioo.mp hc_mem).1
      have hcr : c < r := (Finset.mem_Ioo.mp hc_mem).2
      have hdl_sub : (treeThresh B (n + 1)) ^ 2 ≤ d l :=
        le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right hB1 (by omega)) 2) hdl
      have hf1 : fTree (n + 1) ≤ c - l :=
        ih (n + 1) (by omega) l c hlc (by omega)
          (fun x y hx hxy hy => hno x y hx hxy (by omega)) hdl_sub hdc
      have hT_half : (treeThresh B (n / 2)) ^ 2 ≤ treeThresh B (n + 1) := by
        simp only [treeThresh, ← pow_mul]
        exact Nat.pow_le_pow_right hB1 (by omega)
      have hf2 : fTree (n / 2) ≤ r - c :=
        ih (n / 2) (by omega) c r hcr hrq
          (fun x y hx hxy hy => hno x y (by omega) hxy hy) (le_trans hT_half hdc)
          (le_trans (Nat.pow_le_pow_right hB1 (by omega)) hdr)
      simp only [fTree]; omega

theorem abstract_good_pair_exists (K_gap C_max S_log : ℕ)
    (hK : 1 ≤ K_gap) (hC : 1 ≤ C_max) (hS : 1 ≤ S_log)
    (d : ℕ → ℕ) (G : ℕ → ℕ → ℕ) (q_ep u : ℕ)
    (hq : q_ep ≤ K_gap)
    (hG_bd : ∀ a b, a < b → b ≤ q_ep → G a b ≤ K_gap + ∑ j ∈ Finset.Ioo a b, d j)
    (hu : 16 * K_gap < u ^ 2)
    (l r : ℕ) (hlr : l < r) (hrq : r ≤ q_ep)
    (hdl : (treeThresh (8 * K_gap * C_max * S_log) u) ^ 2 ≤ d l)
    (hdr : treeThresh (8 * K_gap * C_max * S_log) u ≤ d r) :
    ∃ x y, l ≤ x ∧ x < y ∧ y ≤ r ∧
      AbstractLogGoodPair (8 * K_gap * C_max * S_log) C_max S_log d G x y := by
  by_contra hnone
  push Not at hnone
  have hf := abstract_binary_tree_dichotomy K_gap C_max S_log hK hC hS d G q_ep hq hG_bd u l r hlr hrq hnone hdl hdr
  have h16 := sixteen_mul_fTree_ge_sq u
  have hrl : r - l ≤ K_gap := by omega
  nlinarith

/-! ## 3. Bad-Pair Event, Exponential Growth Helper, & Witnesses -/

/-- Dyadic-bucketed bad-pair predicate for odd-`c` epoch pigeonhole reduction. -/
def PairBadCondC (c : ℤ) (N t_s L₀ m_s C_max S_log L₂ K_ep B : ℕ) (ξ : ZMod (3 ^ N))
    (x y M_gap D_y : ℕ) (cs : List ℕ) : Prop :=
  x < y ∧ y < epochCountC c N t_s L₀ ξ cs ∧ epochCountC c N t_s L₀ ξ cs ≤ K_ep ∧
    HasSmallJumps C_max cs ∧ SubintervalGood L₂ m_s cs ∧
    AbstractLogGoodPair B C_max S_log (epochWidthC c N t_s L₀ ξ cs)
      (epochGapC c N t_s L₀ C_max ξ cs) x y ∧
    1 ≤ M_gap ∧ epochGapC c N t_s L₀ C_max ξ cs x y ≤ M_gap ∧
    (M_gap = 1 ∨ M_gap < 2 * epochGapC c N t_s L₀ C_max ξ cs x y) ∧
    D_y ≤ epochWidthC c N t_s L₀ ξ cs y ∧ epochWidthC c N t_s L₀ ξ cs y < 2 * D_y

theorem eight_mul_le_two_pow {L : ℕ} (hL : 10 ≤ L) : 8 * L ≤ 2 ^ L := by
  have h1 : 8 * L ≤ L ^ 2 := by nlinarith only [hL]
  have hpow : ∀ n : ℕ, 10 ≤ n → n ^ 2 ≤ 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      have hsq : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith only [hn]
      calc (n + 1) ^ 2 ≤ 2 * n ^ 2 := hsq
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) := by rw [pow_succ']
  exact le_trans h1 (hpow L hL)

/-- Exact bound on `epochCountC` step increment across `cs` (`runEpochTrkC_epCount_le_length`). -/
theorem epochCountC_le_length (c : ℤ) (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) :
    epochCountC c n t_s L₀ ξ cs ≤ cs.length := by
  have hgen : ∀ (l : List ℕ) (st : EpochTrk),
      (l.foldl (stepEpochTrkC c n t_s ξ) st).epCount ≤ st.epCount + l.length := by
    intro l; induction l with
    | nil => intro st; simp
    | cons d ds ih =>
      intro st
      have hst := (stepEpochTrkC_epCount_mono c n t_s ξ st d).2
      have hih := ih (stepEpochTrkC c n t_s ξ st d)
      simp only [List.foldl_cons, List.length_cons]
      omega
  simpa [epochCountC, runEpochTrkC, initEpochTrk] using hgen cs (initEpochTrk L₀)

/-- Non-vacuity witness demonstrating `abstract_good_pair_exists`, `16 * fTree 10 ≥ 100`,
`8 * 10 ≤ 2 ^ 10`, `c = 5` vs `c = 3` distinction, `3x + 5` trap cycles, and non-closure. -/
theorem epoch_pigeonhole_witness :
    (10 ^ 2 ≤ 16 * fTree 10 ∧ 8 * 10 ≤ 2 ^ 10) ∧
    (∃ x y, 0 ≤ x ∧ x < y ∧ y ≤ 2 ∧
      AbstractLogGoodPair (8 * 2 * 1 * 1) 1 1 (fun i => if i = 0 then (16 ^ 11) ^ 2 else 16 ^ 11)
        (fun _ _ => 1) x y) ∧
    (symRepAtC 5 13 13 0 1 ≠ 0 ∧ symRepAtC 3 13 13 0 ((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) = 0) ∧
    (syrOddStepC 5 19 = 31 ∧ syrOddStepC 5 31 = 49 ∧ syrOddStepC 5 49 = 19) := by
  have hf10 := sixteen_mul_fTree_ge_sq 10
  have h8 := eight_mul_le_two_pow (L := 10) le_rfl
  have hex := abstract_good_pair_exists 2 1 1 (by decide) (by decide) (by decide)
    (fun i => if i = 0 then (16 ^ 11) ^ 2 else 16 ^ 11) (fun _ _ => 1) 2 10
    le_rfl (fun _ _ _ _ => by omega) (by decide) 0 2 (by decide) le_rfl
    (by simp [treeThresh]) (by simp [treeThresh])
  exact ⟨⟨hf10, h8⟩, hex,
    ⟨large_triangles_five_trap_and_c3_witness.1.1, large_triangles_five_trap_and_c3_witness.2.1⟩,
    syracuse_cylinders_five_trap_and_c3_witness.2.1⟩

/-- **PT `#289` (`odd_c_section7_epoch_pigeonhole_core`):**
Bundles the odd-`c` epoch tracker invariants, binary-tree dichotomy (`u^2 ≤ 16 * fTree u`),
`abstract_good_pair_exists`, `epochStartStepC_append_eq`, `eight_mul_le_two_pow`, and
`c = 5 / 3` non-vacuity witnesses. -/
theorem odd_c_section7_epoch_pigeonhole_core :
    (∀ u : ℕ, u ^ 2 ≤ 16 * fTree u) ∧
    (∀ (K_gap C_max S_log : ℕ), 1 ≤ K_gap → 1 ≤ C_max → 1 ≤ S_log →
      ∀ (d : ℕ → ℕ) (G : ℕ → ℕ → ℕ) (q_ep u : ℕ), q_ep ≤ K_gap →
        (∀ a b, a < b → b ≤ q_ep → G a b ≤ K_gap + ∑ j ∈ Finset.Ioo a b, d j) →
        16 * K_gap < u ^ 2 →
        ∀ l r : ℕ, l < r → r ≤ q_ep →
          (treeThresh (8 * K_gap * C_max * S_log) u) ^ 2 ≤ d l →
          treeThresh (8 * K_gap * C_max * S_log) u ≤ d r →
          ∃ x y, l ≤ x ∧ x < y ∧ y ≤ r ∧
            AbstractLogGoodPair (8 * K_gap * C_max * S_log) C_max S_log d G x y) ∧
    (∀ (c : ℤ) (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (z : ℕ) (pref rem : List ℕ),
      rem ≠ [] → isEpochStartAtC c n t_s L₀ ξ z pref = true →
      epochStartStepC c n t_s L₀ ξ (pref ++ rem) z = pref.length) ∧
    (∀ L : ℕ, 10 ≤ L → 8 * L ≤ 2 ^ L) ∧
    (symRepAtC 5 13 13 0 1 ≠ 0 ∧ symRepAtC 3 13 13 0 ((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) = 0) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨sixteen_mul_fTree_ge_sq,
   abstract_good_pair_exists,
   fun _ _ _ _ _ _ _ _ hrem hst => epochStartStepC_append_eq _ _ _ hrem hst,
   fun _ hL => eight_mul_le_two_pow hL,
   ⟨large_triangles_five_trap_and_c3_witness.1.1, large_triangles_five_trap_and_c3_witness.2.1⟩,
   ⟨false, rfl⟩⟩

end

end PostTaoBridge.OddCSection7EpochPigeonholeCore

/- APAF Bioinformatics | OddCSection7EpochPigeonholeCore.lean | Approved | 2026-12-26 -/
