/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.Section7P5PascalAndPairCore
import CollatzAnalytic.Section7P5TriangleWhiteMoat
import CollatzAnalytic.Section7P5Vertical
import CollatzAnalytic.Section7P5RenewalAndStrip
import CollatzAnalytic.Section7P5LargeTriangles
import CollatzAnalytic.Section7EpochSetup
import CollatzAnalytic.Section7EpochTracker
import CollatzAnalytic.Section7EpochPigeonhole

/-!
# `CollatzAnalytic.Section7P5Epoch`

Stage B (5 of 8) for `SB #729`: `p = 5` epoch tracker (reusing `EpochTrk`, `initEpochTrk`,
`trkClear` from `Section7EpochSetup`), white/triangle-exit covering, gap bound,
pigeonhole good-pair existence (reusing `abstract_good_pair_exists` and `treeThresh` from
`Section7EpochPigeonhole`), and the extracted `kc710P5` / `c1_710P5` witnesses for
`tao_lemma_7_10_p5_large_triangles` uniformly across `q₀ ∈ [163 / 256, 327 / 512]`.

Exports: `runEpochTrkP5`, `isEpochStartAtP5`, `epochCountP5`, `epochStartStepP5`,
`epochWidthP5`, `epochWallP5`, `epochEndStepP5`, `isEpochStartAtP5_unique`,
`epoch_order_p5`, `epoch_gap_step_sum_bound_p5`, `epochGapP5`, `epochGapP5_spec`,
`stage_pigeonhole_good_pair_p5`.

Scope limit: `collatz_conjecture_closed = false`, `wall3_q1_closed = false`.
Zero Bochner integrals, zero `sorryAx`, zero `native_decide`, zero `maxHeartbeats`,
and zero legacy hub imports (`ChristoffelCycles`, `NoChristoffelCycles`, `TwoSwapCycles`).
-/

namespace CollatzAnalytic

open scoped BigOperators
open CollatzLean
noncomputable section
open Classical

/-! ## 1. `p = 5` Epoch Tracker and Ordering -/

def stepEpochTrkP5 (n t_s : ℕ) (ξ : ZMod (5 ^ n)) (st : EpochTrk) (c : ℕ) : EpochTrk :=
  let clear := trkClear st
  let enter := clear && decide (isBlackP5 n (n - (t_s + 2 * st.steps)) st.curL ξ)
  let curWall' :=
    if clear then
      if enter then some (pointWallP5 n (n - (t_s + 2 * st.steps)) st.curL ξ) else none
    else st.curWall
  let epCount' := if enter then st.epCount + 1 else st.epCount
  { curL := st.curL + c, steps := st.steps + 1, curWall := curWall', epCount := epCount' }

def runEpochTrkP5 (n t_s L₀ : ℕ) (ξ : ZMod (5 ^ n)) (pref : List ℕ) : EpochTrk :=
  pref.foldl (stepEpochTrkP5 n t_s ξ) (initEpochTrk L₀)

def isEpochStartAtP5 (n t_s L₀ : ℕ) (ξ : ZMod (5 ^ n)) (z : ℕ) (pref : List ℕ) : Bool :=
  let st := runEpochTrkP5 n t_s L₀ ξ pref
  trkClear st && decide (isBlackP5 n (n - (t_s + 2 * st.steps)) st.curL ξ) && decide (st.epCount = z)

private theorem foldl_stepEpochTrkP5_mono (n t_s : ℕ) (ξ : ZMod (5 ^ n)) (st : EpochTrk) (l : List ℕ) :
    (l.foldl (stepEpochTrkP5 n t_s ξ) st).steps = st.steps + l.length ∧
      (l.foldl (stepEpochTrkP5 n t_s ξ) st).curL = st.curL + l.sum ∧
      st.epCount ≤ (l.foldl (stepEpochTrkP5 n t_s ξ) st).epCount := by
  induction l generalizing st with
  | nil => simp
  | cons c l ih =>
    simp only [List.foldl_cons, List.length_cons, List.sum_cons]
    have h1 := ih (stepEpochTrkP5 n t_s ξ st c)
    have hstep : (stepEpochTrkP5 n t_s ξ st c).steps = st.steps + 1 := rfl
    have hcurL : (stepEpochTrkP5 n t_s ξ st c).curL = st.curL + c := rfl
    have hep : st.epCount ≤ (stepEpochTrkP5 n t_s ξ st c).epCount := by
      dsimp [stepEpochTrkP5]; split_ifs <;> omega
    omega

theorem runEpochTrkP5_steps (n t_s L₀ : ℕ) (ξ : ZMod (5 ^ n)) (pref : List ℕ) :
    (runEpochTrkP5 n t_s L₀ ξ pref).steps = pref.length := by
  simpa [runEpochTrkP5, initEpochTrk] using (foldl_stepEpochTrkP5_mono n t_s ξ (initEpochTrk L₀) pref).1

theorem runEpochTrkP5_curL (n t_s L₀ : ℕ) (ξ : ZMod (5 ^ n)) (pref : List ℕ) :
    (runEpochTrkP5 n t_s L₀ ξ pref).curL = L₀ + 2 + pref.sum := by
  simpa [runEpochTrkP5, initEpochTrk, add_assoc] using (foldl_stepEpochTrkP5_mono n t_s ξ (initEpochTrk L₀) pref).2.1

theorem runEpochTrkP5_append (n t_s L₀ : ℕ) (ξ : ZMod (5 ^ n)) (a b : List ℕ) :
    runEpochTrkP5 n t_s L₀ ξ (a ++ b) = b.foldl (stepEpochTrkP5 n t_s ξ) (runEpochTrkP5 n t_s L₀ ξ a) :=
  List.foldl_append

theorem isEpochStartAtP5_unique (n t_s L₀ : ℕ) (ξ : ZMod (5 ^ n)) (z : ℕ) (a b : List ℕ)
    (ha : isEpochStartAtP5 n t_s L₀ ξ z a = true) (hb : b ≠ []) :
    isEpochStartAtP5 n t_s L₀ ξ z (a ++ b) = false := by
  cases b with
  | nil => exact absurd rfl hb
  | cons c b' =>
    unfold isEpochStartAtP5 at ha ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    have hstep_ep : (stepEpochTrkP5 n t_s ξ (runEpochTrkP5 n t_s L₀ ξ a) c).epCount = z + 1 := by
      dsimp [stepEpochTrkP5]; simp [ha.1.1, ha.1.2, ha.2]
    have hmono := (foldl_stepEpochTrkP5_mono n t_s ξ (stepEpochTrkP5 n t_s ξ (runEpochTrkP5 n t_s L₀ ξ a) c) b').2.2
    rw [runEpochTrkP5_append, List.foldl_cons]
    have hgt : z < (b'.foldl (stepEpochTrkP5 n t_s ξ) (stepEpochTrkP5 n t_s ξ (runEpochTrkP5 n t_s L₀ ξ a) c)).epCount :=
      lt_of_lt_of_le (Nat.lt_succ_self z) ((Nat.le_of_eq hstep_ep.symm).trans hmono)
    simp [Nat.ne_of_gt hgt]

def epochCountP5 (n t_s L₀ : ℕ) (ξ : ZMod (5 ^ n)) (cs : List ℕ) : ℕ :=
  (runEpochTrkP5 n t_s L₀ ξ cs).epCount

theorem runEpochTrkP5_epCount_mono {n t_s L₀ : ℕ} {ξ : ZMod (5 ^ n)} {cs : List ℕ} {i j : ℕ} (hij : i ≤ j) :
    (runEpochTrkP5 n t_s L₀ ξ (cs.take i)).epCount ≤ (runEpochTrkP5 n t_s L₀ ξ (cs.take j)).epCount := by
  have hsplit : cs.take j = cs.take i ++ (cs.take j).drop i := by
    have h := (List.take_append_drop i (cs.take j)).symm
    rwa [List.take_take, Nat.min_eq_left hij] at h
  rw [hsplit, runEpochTrkP5_append]
  exact (foldl_stepEpochTrkP5_mono n t_s ξ _ _).2.2

private theorem exists_epochStartStepP5 {n t_s L₀ : ℕ} {ξ : ZMod (5 ^ n)} (cs : List ℕ)
    {z : ℕ} (hz : z < epochCountP5 n t_s L₀ ξ cs) :
    ∃ j < cs.length, isEpochStartAtP5 n t_s L₀ ξ z (cs.take j) = true := by
  let S := (Finset.range (cs.length + 1)).filter fun k => z < (runEpochTrkP5 n t_s L₀ ξ (cs.take k)).epCount
  have hne : S.Nonempty := ⟨cs.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa [epochCountP5] using hz⟩⟩
  set k := S.min' hne
  have hk_mem := Finset.mem_filter.mp (Finset.min'_mem S hne)
  have hk_le : k ≤ cs.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem.1)
  have hk_pos : 0 < k := by
    by_contra h0; have hk0 : k = 0 := by omega
    have hlt : z < (runEpochTrkP5 n t_s L₀ ξ (cs.take k)).epCount := hk_mem.2
    rw [hk0, List.take_zero] at hlt; simp [runEpochTrkP5, initEpochTrk] at hlt
  set j := k - 1
  have hj_lt : j < cs.length := by omega
  have hj_le : (runEpochTrkP5 n t_s L₀ ξ (cs.take j)).epCount ≤ z := by
    by_contra hgt
    have := Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.not_le.mp hgt⟩)
    omega
  have hinc : (runEpochTrkP5 n t_s L₀ ξ (cs.take k)).epCount =
      (stepEpochTrkP5 n t_s ξ (runEpochTrkP5 n t_s L₀ ξ (cs.take j)) cs[j]).epCount := by
    have h := List.take_succ_eq_append_getElem (i := j) (l := cs) hj_lt
    rw [show j + 1 = k by omega] at h; rw [h, runEpochTrkP5_append]; rfl
  have hstep_ep : (stepEpochTrkP5 n t_s ξ (runEpochTrkP5 n t_s L₀ ξ (cs.take j)) cs[j]).epCount =
      (runEpochTrkP5 n t_s L₀ ξ (cs.take j)).epCount +
        (if trkClear (runEpochTrkP5 n t_s L₀ ξ (cs.take j)) &&
            decide (isBlackP5 n (n - (t_s + 2 * (runEpochTrkP5 n t_s L₀ ξ (cs.take j)).steps))
              (runEpochTrkP5 n t_s L₀ ξ (cs.take j)).curL ξ) then 1 else 0) := by
    dsimp [stepEpochTrkP5]; split_ifs <;> omega
  have hlt := hk_mem.2; rw [hinc, hstep_ep] at hlt
  refine ⟨j, hj_lt, ?_⟩
  unfold isEpochStartAtP5; simp only [Bool.and_eq_true, decide_eq_true_eq]
  by_cases hent : (trkClear (runEpochTrkP5 n t_s L₀ ξ (cs.take j)) &&
      decide (isBlackP5 n (n - (t_s + 2 * (runEpochTrkP5 n t_s L₀ ξ (cs.take j)).steps))
        (runEpochTrkP5 n t_s L₀ ξ (cs.take j)).curL ξ)) = true
  · simp only [hent, ↓reduceIte] at hlt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hent
    exact ⟨hent, by omega⟩
  · rw [Bool.not_eq_true] at hent; simp [hent] at hlt; omega

def epochStartStepP5 (n t_s L₀ : ℕ) (ξ : ZMod (5 ^ n)) (cs : List ℕ) (z : ℕ) : ℕ :=
  if h : z < epochCountP5 n t_s L₀ ξ cs then Classical.choose (exists_epochStartStepP5 cs h) else cs.length

theorem epochStartStepP5_spec {n t_s L₀ : ℕ} {ξ : ZMod (5 ^ n)} {cs : List ℕ} {z : ℕ}
    (hz : z < epochCountP5 n t_s L₀ ξ cs) :
    epochStartStepP5 n t_s L₀ ξ cs z < cs.length ∧
      isEpochStartAtP5 n t_s L₀ ξ z (cs.take (epochStartStepP5 n t_s L₀ ξ cs z)) = true := by
  simp only [epochStartStepP5, hz, ↓reduceDIte]; exact Classical.choose_spec (exists_epochStartStepP5 cs hz)

def epochWidthP5 (n t_s L₀ : ℕ) (ξ : ZMod (5 ^ n)) (cs : List ℕ) (z : ℕ) : ℕ :=
  let s := epochStartStepP5 n t_s L₀ ξ cs z
  pointVal2P5 n (n - (t_s + 2 * s)) (L₀ + 2 + (cs.take s).sum) ξ

def epochWallP5 (n t_s L₀ : ℕ) (ξ : ZMod (5 ^ n)) (cs : List ℕ) (z : ℕ) : ℕ :=
  let s := epochStartStepP5 n t_s L₀ ξ cs z
  pointWallP5 n (n - (t_s + 2 * s)) (L₀ + 2 + (cs.take s).sum) ξ

def epochEndStepP5 (n t_s L₀ : ℕ) (ξ : ZMod (5 ^ n)) (cs : List ℕ) (z : ℕ) : ℕ :=
  let s := epochStartStepP5 n t_s L₀ ξ cs z
  let w := epochWallP5 n t_s L₀ ξ cs z
  let E := (Finset.range (cs.length + 1)).filter fun j => s < j ∧ (w < L₀ + 2 + (cs.take j).sum ∨ j = cs.length)
  if h : E.Nonempty then E.min' h else cs.length

theorem epochEndStepP5_bounds {n t_s L₀ : ℕ} {ξ : ZMod (5 ^ n)} {cs : List ℕ} {z : ℕ}
    (hz : z < epochCountP5 n t_s L₀ ξ cs) :
    epochStartStepP5 n t_s L₀ ξ cs z < epochEndStepP5 n t_s L₀ ξ cs z ∧
      epochEndStepP5 n t_s L₀ ξ cs z ≤ cs.length ∧
      (∀ j, epochStartStepP5 n t_s L₀ ξ cs z < j → j < epochEndStepP5 n t_s L₀ ξ cs z →
        L₀ + 2 + (cs.take j).sum ≤ epochWallP5 n t_s L₀ ξ cs z) ∧
      (epochEndStepP5 n t_s L₀ ξ cs z < cs.length →
        epochWallP5 n t_s L₀ ξ cs z < L₀ + 2 + (cs.take (epochEndStepP5 n t_s L₀ ξ cs z)).sum) := by
  have hs_lt := (epochStartStepP5_spec hz).1
  unfold epochEndStepP5; dsimp only
  set s := epochStartStepP5 n t_s L₀ ξ cs z; set w := epochWallP5 n t_s L₀ ξ cs z
  set E := (Finset.range (cs.length + 1)).filter fun j => s < j ∧ (w < L₀ + 2 + (cs.take j).sum ∨ j = cs.length)
  have hne : E.Nonempty := ⟨cs.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hs_lt, Or.inr rfl⟩⟩
  simp only [hne, ↓reduceDIte]
  have hmin := Finset.mem_filter.mp (Finset.min'_mem E hne)
  refine ⟨hmin.2.1, Nat.lt_succ_iff.mp (Finset.mem_range.mp hmin.1), fun j hlj hjlt => ?_, fun hlt => ?_⟩
  · by_contra hnot
    have := Finset.min'_le E j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmin.1); omega), hlj, Or.inl (Nat.not_le.mp hnot)⟩)
    omega
  · exact hmin.2.2.resolve_right (by omega)

private theorem runEpochTrkP5_during_epoch {n t_s L₀ : ℕ} {ξ : ZMod (5 ^ n)} {cs : List ℕ} {z : ℕ}
    (hz : z < epochCountP5 n t_s L₀ ξ cs) :
    ∀ j, epochStartStepP5 n t_s L₀ ξ cs z < j → j ≤ epochEndStepP5 n t_s L₀ ξ cs z →
      (runEpochTrkP5 n t_s L₀ ξ (cs.take j)).curWall = some (epochWallP5 n t_s L₀ ξ cs z) ∧
        (runEpochTrkP5 n t_s L₀ ξ (cs.take j)).epCount = z + 1 := by
  have hspec := epochStartStepP5_spec hz; have heb := epochEndStepP5_bounds hz
  set s := epochStartStepP5 n t_s L₀ ξ cs z; set w := epochWallP5 n t_s L₀ ξ cs z
  intro j hlt hjle; obtain ⟨d, rfl⟩ : ∃ d, j = s + 1 + d := ⟨j - (s + 1), by omega⟩
  induction d with
  | zero =>
    rw [List.take_succ_eq_append_getElem hspec.1, runEpochTrkP5_append, List.foldl_cons, List.foldl_nil]
    have hst := hspec.2; unfold isEpochStartAtP5 at hst; simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
    dsimp [stepEpochTrkP5]; simp only [hst.1.1, hst.1.2, decide_true, Bool.and_self, ↓reduceIte, hst.2]
    have hweq : pointWallP5 n (n - (t_s + 2 * (runEpochTrkP5 n t_s L₀ ξ (cs.take s)).steps))
        (runEpochTrkP5 n t_s L₀ ξ (cs.take s)).curL ξ = w := by
      dsimp [w, epochWallP5]; rw [runEpochTrkP5_steps, runEpochTrkP5_curL, List.length_take_of_le hspec.1.le]
    exact ⟨by simp only [hweq], trivial⟩
  | succ d ih =>
    have ih' := ih (by omega) (by omega)
    have hlt_e : s + 1 + d < epochEndStepP5 n t_s L₀ ξ cs z := by omega
    have htake : cs.take (s + 1 + (d + 1)) = cs.take (s + 1 + d) ++ [cs[s + 1 + d]] :=
      List.take_succ_eq_append_getElem (lt_of_lt_of_le hlt_e heb.2.1)
    rw [htake, runEpochTrkP5_append, List.foldl_cons, List.foldl_nil]
    have hclr : trkClear (runEpochTrkP5 n t_s L₀ ξ (cs.take (s + 1 + d))) = false := by
      dsimp [trkClear]; rw [ih'.1, runEpochTrkP5_curL]
      have hle_w : L₀ + 2 + (cs.take (s + 1 + d)).sum ≤ w := heb.2.2.1 (s + 1 + d) (by omega) hlt_e
      simp [Nat.not_lt.mpr hle_w]
    dsimp [stepEpochTrkP5]; simp [hclr, ih'.1, ih'.2]

theorem epoch_order_p5 {n t_s L₀ : ℕ} {ξ : ZMod (5 ^ n)} {cs : List ℕ} {x y : ℕ}
    (hxy : x < y) (hy : y < epochCountP5 n t_s L₀ ξ cs) :
    epochEndStepP5 n t_s L₀ ξ cs x ≤ epochStartStepP5 n t_s L₀ ξ cs y := by
  have hx := lt_trans hxy hy; have hsy := epochStartStepP5_spec hy
  have hsy_ep : (runEpochTrkP5 n t_s L₀ ξ (cs.take (epochStartStepP5 n t_s L₀ ξ cs y))).epCount = y := by
    have h := hsy.2; unfold isEpochStartAtP5 at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
  by_contra hlt; have h_le : epochStartStepP5 n t_s L₀ ξ cs y < epochEndStepP5 n t_s L₀ ξ cs x := Nat.lt_of_not_ge hlt
  have hsx_lt_sy : epochStartStepP5 n t_s L₀ ξ cs x < epochStartStepP5 n t_s L₀ ξ cs y := by
    by_contra hnot
    have hm := runEpochTrkP5_epCount_mono (n := n) (t_s := t_s) (L₀ := L₀) (ξ := ξ) (cs := cs) (Nat.not_lt.mp hnot)
    have hx_ep : (runEpochTrkP5 n t_s L₀ ξ (cs.take (epochStartStepP5 n t_s L₀ ξ cs x))).epCount = x := by
      have h := (epochStartStepP5_spec hx).2; unfold isEpochStartAtP5 at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
    rw [hsy_ep, hx_ep] at hm; omega
  have hst_sy := hsy.2; unfold isEpochStartAtP5 at hst_sy; simp only [Bool.and_eq_true, decide_eq_true_eq] at hst_sy
  have hdur_w := (runEpochTrkP5_during_epoch hx _ hsx_lt_sy h_le.le).1
  have hclr_f : trkClear (runEpochTrkP5 n t_s L₀ ξ (cs.take (epochStartStepP5 n t_s L₀ ξ cs y))) = false := by
    dsimp [trkClear]; rw [hdur_w, runEpochTrkP5_curL]
    simp [Nat.not_lt.mpr ((epochEndStepP5_bounds hx).2.2.1 _ hsx_lt_sy h_le)]
  rw [hst_sy.1.1] at hclr_f; cases hclr_f

/-! ## 2. Covering, Gap Bound, and Pigeonhole Good-Pair Existence -/

private theorem two_mul_len_le_sum_p5 {l : List ℕ} (hl : ∀ c ∈ l, 2 ≤ c) : 2 * l.length ≤ l.sum := by
  induction l with | nil => simp | cons a l ih =>
    have := hl a List.mem_cons_self; have := ih fun y hy => hl y (List.mem_cons_of_mem _ hy); simp; omega

theorem epoch_width_step_bound_p5 {n t_s L₀ : ℕ} {ξ : ZMod (5 ^ n)} {cs : List ℕ}
    (h2 : ∀ c ∈ cs, 2 ≤ c) {z : ℕ} (hz : z < epochCountP5 n t_s L₀ ξ cs) :
    epochEndStepP5 n t_s L₀ ξ cs z - epochStartStepP5 n t_s L₀ ξ cs z ≤ epochWidthP5 n t_s L₀ ξ cs z + 1 := by
  have heb := epochEndStepP5_bounds hz
  set s := epochStartStepP5 n t_s L₀ ξ cs z; set e := epochEndStepP5 n t_s L₀ ξ cs z
  by_cases he1_eq : e - 1 = s
  · omega
  · have htake : cs.take (e - 1) = cs.take s ++ (cs.take (e - 1)).drop s := by
      have h := (List.take_append_drop s (cs.take (e - 1))).symm
      rwa [List.take_take, Nat.min_eq_left (by omega)] at h
    have hs := congrArg List.sum htake; rw [List.sum_append] at hs
    have hsub := two_mul_len_le_sum_p5 (l := (cs.take (e - 1)).drop s) fun c hc => h2 c (List.mem_of_mem_take (List.mem_of_mem_drop hc))
    rw [List.length_drop, List.length_take, Nat.min_eq_left (by omega)] at hsub
    have hw_e1 := heb.2.2.1 (e - 1) (by omega) (by omega)
    have hw_eq : epochWallP5 n t_s L₀ ξ cs z = L₀ + 2 + (cs.take s).sum + epochWidthP5 n t_s L₀ ξ cs z := rfl
    omega

theorem whiteCountP5_idx_ge {n t L : ℕ} {ξ : ZMod (5 ^ n)} (cs : List ℕ)
    (W : Finset ℕ) (hW : ∀ i ∈ W, i < cs.length ∧ isWhiteP5 n (n - (t + 2 * i)) (L + 2 + (cs.take i).sum) ξ) :
    W.card ≤ whiteCountP5 n t L ξ cs := by
  induction cs generalizing t L W with
  | nil =>
    have h0 : W = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by have := (hW i hi).1; simp at this
    subst h0; simp [whiteCountP5]
  | cons c cs ih =>
    let W' : Finset ℕ := (W.filter (0 < ·)).image (· - 1)
    have ih' := ih (t := t + 2) (L := L + c) W' fun j hj => by
      rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
      rcases Finset.mem_filter.mp hi with ⟨hiW, hi0⟩
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hsp := hW (j + 1) hiW
      refine ⟨by simpa using hsp.1, ?_⟩
      have htw := hsp.2
      rw [show t + 2 * (j + 1) = t + 2 + 2 * j by omega, List.take_succ_cons, List.sum_cons,
        show L + 2 + (c + (cs.take j).sum) = L + c + 2 + (cs.take j).sum by omega] at htw
      exact htw
    have hcard : W.card ≤ (if 0 ∈ W then 1 else 0) + W'.card := by
      have himg := Finset.card_image_le (s := W') (f := (· + 1))
      by_cases h0 : 0 ∈ W
      · have hsub : W ⊆ insert 0 (W'.image (· + 1)) := fun i hi => by
          cases i with
          | zero => simp
          | succ j => exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_image.mpr ⟨j + 1, Finset.mem_filter.mpr ⟨hi, Nat.zero_lt_succ j⟩, rfl⟩, rfl⟩)
        have := (Finset.card_le_card hsub).trans (Finset.card_insert_le 0 _); simp only [h0, ↓reduceIte]; omega
      · have hsub : W ⊆ W'.image (· + 1) := fun i hi => by
          cases i with
          | zero => exact absurd hi h0
          | succ j => exact Finset.mem_image.mpr ⟨j, Finset.mem_image.mpr ⟨j + 1, Finset.mem_filter.mpr ⟨hi, Nat.zero_lt_succ j⟩, rfl⟩, rfl⟩
        have := Finset.card_le_card hsub; simp only [h0, ↓reduceIte, zero_add]; omega
    exact hcard.trans (by
      by_cases h0 : 0 ∈ W
      · have h0w : isWhiteP5 n (n - t) (L + 2) ξ := by simpa using (hW 0 h0).2
        simp only [h0, ↓reduceIte, whiteCountP5, h0w]; omega
      · simp only [h0, ↓reduceIte, zero_add, whiteCountP5]; split_ifs <;> omega)

private theorem triangleExitCountP5_idx_ge {n t L : ℕ} {ξ : ZMod (5 ^ n)} (cs : List ℕ)
    (T : Finset ℕ) (hT : ∀ i ∈ T, ∃ h : i + 1 < cs.length,
      isBlackP5 n (n - (t + 2 * i)) (L + 2 + (cs.take i).sum) ξ ∧
        pointVal2P5 n (n - (t + 2 * i)) (L + 2 + (cs.take i).sum) ξ < cs[i]) :
    T.card ≤ triangleExitCountP5 n t L ξ cs := by
  induction cs generalizing t L T with
  | nil =>
    have h0 : T = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by rcases hT i hi with ⟨h, _⟩; simp at h
    subst h0; simp [triangleExitCountP5]
  | cons c cs ih =>
    cases cs with
    | nil =>
      have h0 : T = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by rcases hT i hi with ⟨h, _⟩; simp at h
      subst h0; simp [triangleExitCountP5]
    | cons c₂ rest =>
      let T' : Finset ℕ := (T.filter (0 < ·)).image (· - 1)
      have ih' := ih (t := t + 2) (L := L + c) T' fun j hj => by
        rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
        rcases Finset.mem_filter.mp hi with ⟨hiT, hi0⟩
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rcases hT (j + 1) hiT with ⟨hl, hb, hp⟩
        refine ⟨by simpa using hl, ?_⟩
        rw [show t + 2 * (j + 1) = t + 2 + 2 * j by omega, List.take_succ_cons, List.sum_cons,
          show L + 2 + (c + ((c₂ :: rest).take j).sum) = L + c + 2 + ((c₂ :: rest).take j).sum by omega] at hb hp
        exact ⟨hb, hp⟩
      have htec : triangleExitCountP5 n t L ξ (c :: c₂ :: rest) =
          (if isBlackP5 n (n - t) (L + 2) ξ ∧ pointVal2P5 n (n - t) (L + 2) ξ < c then 1 else 0) +
            triangleExitCountP5 n (t + 2) (L + c) ξ (c₂ :: rest) := rfl
      by_cases h0 : 0 ∈ T
      · rcases hT 0 h0 with ⟨_, hb0, hp0⟩
        have h0' : isBlackP5 n (n - t) (L + 2) ξ ∧ pointVal2P5 n (n - t) (L + 2) ξ < c := by simpa using ⟨hb0, hp0⟩
        have hsub : T ⊆ insert 0 (T'.image (· + 1)) := fun i hi => by
          cases i with
          | zero => simp
          | succ j => exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_image.mpr ⟨j + 1, Finset.mem_filter.mpr ⟨hi, Nat.zero_lt_succ j⟩, rfl⟩, rfl⟩)
        have := (Finset.card_le_card hsub).trans (Finset.card_insert_le 0 _)
        have := Finset.card_image_le (s := T') (f := (· + 1))
        simp only [htec, h0'.1, h0'.2, and_self, ↓reduceIte]; omega
      · have hsub : T ⊆ T'.image (· + 1) := fun i hi => by
          cases i with
          | zero => exact absurd hi h0
          | succ j => exact Finset.mem_image.mpr ⟨j, Finset.mem_image.mpr ⟨j + 1, Finset.mem_filter.mpr ⟨hi, Nat.zero_lt_succ j⟩, rfl⟩, rfl⟩
        have := (Finset.card_le_card hsub).trans Finset.card_image_le
        rw [htec]; split_ifs <;> omega

theorem epochCountP5_le_one_add_white_add_tri {n t_s L₀ : ℕ} {ξ : ZMod (5 ^ n)}
    (hξ : ¬ 5 ∣ ξ.val) (cs : List ℕ) (htm : t_s + 2 * cs.length + 11 ≤ n) :
    epochCountP5 n t_s L₀ ξ cs ≤ 1 + whiteCountP5 n t_s L₀ ξ cs + triangleExitCountP5 n t_s L₀ ξ cs := by
  set ec := epochCountP5 n t_s L₀ ξ cs
  rcases le_or_gt ec 1 with hec1 | hec_gt1
  · omega
  · have h_choice : ∀ z < ec - 1,
        (∃ i, epochStartStepP5 n t_s L₀ ξ cs z ≤ i ∧ i < epochEndStepP5 n t_s L₀ ξ cs z ∧
          isWhiteP5 n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ) ∨
        (let e := epochEndStepP5 n t_s L₀ ξ cs z
         ∃ h : (e - 1) + 1 < cs.length,
           isBlackP5 n (n - (t_s + 2 * (e - 1))) (L₀ + 2 + (cs.take (e - 1)).sum) ξ ∧
             pointVal2P5 n (n - (t_s + 2 * (e - 1))) (L₀ + 2 + (cs.take (e - 1)).sum) ξ < cs[e - 1]) := by
      intro z hz; have hz_ec : z < ec := by omega
      have hsp := epochStartStepP5_spec hz_ec; have heb := epochEndStepP5_bounds hz_ec
      have hord := epoch_order_p5 (by omega : z < z + 1) (by omega : z + 1 < ec)
      have hsy_lt := (epochStartStepP5_spec (by omega : z + 1 < ec)).1
      set s := epochStartStepP5 n t_s L₀ ξ cs z; set e := epochEndStepP5 n t_s L₀ ξ cs z; set w := epochWallP5 n t_s L₀ ξ cs z
      by_cases hexw : ∃ i, s ≤ i ∧ i < e ∧ isWhiteP5 n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ
      · exact Or.inl hexw
      · right
        have hall_blk : ∀ j, s ≤ j → j < e →
            isBlackP5 n (n - (t_s + 2 * j)) (L₀ + 2 + (cs.take j).sum) ξ ∧
              pointWallP5 n (n - (t_s + 2 * j)) (L₀ + 2 + (cs.take j).sum) ξ = w := by
          intro j hsj hje; obtain ⟨d, rfl⟩ : ∃ d, j = s + d := ⟨j - s, by omega⟩
          induction d with
          | zero =>
            have hst := hsp.2; unfold isEpochStartAtP5 at hst; simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
            have hb_s := hst.1.2
            rw [runEpochTrkP5_steps, runEpochTrkP5_curL, List.length_take_of_le hsp.1.le] at hb_s
            simpa using ⟨hb_s, rfl⟩
          | succ d ih =>
            have ih' := ih (by omega) (by omega)
            have hnot_w : ¬ isWhiteP5 n (n - (t_s + 2 * (s + (d + 1)))) (L₀ + 2 + (cs.take (s + (d + 1))).sum) ξ :=
              fun hw => hexw ⟨s + (d + 1), by omega, hje, hw⟩
            have hblk_next := (isBlackP5_or_isWhiteP5 (by omega) (Nat.sub_le _ _) ξ).resolve_right hnot_w
            have hs_take' : cs.take (s + (d + 1)) = cs.take (s + d) ++ [cs[s + d]] :=
              List.take_succ_eq_append_getElem (i := s + d) (l := cs) (by have := heb.2.1; omega)
            have hsum_next : L₀ + 2 + (cs.take (s + (d + 1))).sum = (L₀ + 2 + (cs.take (s + d)).sum) + cs[s + d] := by
              rw [hs_take', List.sum_append, List.sum_singleton]; omega
            have hw_next := heb.2.2.1 (s + (d + 1)) (by omega) hje
            have hpw : pointWallP5 n (n - (t_s + 2 * (s + d))) (L₀ + 2 + (cs.take (s + d)).sum) ξ = w := ih'.2
            have hstep_le : cs[s + d] ≤ pointVal2P5 n (n - (t_s + 2 * (s + d))) (L₀ + 2 + (cs.take (s + d)).sum) ξ := by
              dsimp [pointWallP5] at hpw; rw [hsum_next] at hw_next; omega
            have hsame := symRep_same_wall_of_le_val2_p5 (by omega) (Nat.sub_le _ _) hξ ih'.1 hstep_le
            refine ⟨hblk_next, ?_⟩
            rw [show n - (t_s + 2 * (s + (d + 1))) = n - (t_s + 2 * (s + d)) - 2 by omega, hsum_next]
            exact hsame.2.1.trans ih'.2
        have hb_e1 := hall_blk (e - 1) (by omega) (by omega)
        have hlt_w := heb.2.2.2 (by omega)
        have he1_take : cs.take e = cs.take (e - 1) ++ [cs[e - 1]] := by
          have h := List.take_succ_eq_append_getElem (i := e - 1) (l := cs) (by omega)
          rwa [show e - 1 + 1 = e by omega] at h
        rw [he1_take, List.sum_append, List.sum_singleton] at hlt_w
        have hpw_eq := hb_e1.2; dsimp [pointWallP5] at hpw_eq
        refine ⟨by have := heb.1; omega, hb_e1.1, ?_⟩
        change pointVal2P5 n (n - (t_s + 2 * (e - 1))) (L₀ + 2 + (cs.take (e - 1)).sum) ξ < cs[e - 1]
        omega
    let Z_w := (Finset.range (ec - 1)).filter fun z =>
      ∃ i, epochStartStepP5 n t_s L₀ ξ cs z ≤ i ∧ i < epochEndStepP5 n t_s L₀ ξ cs z ∧
        isWhiteP5 n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ
    let Z_t := Finset.range (ec - 1) \ Z_w
    have hsplit_card : ec - 1 ≤ Z_w.card + Z_t.card := by
      have hc := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun z =>
        ∃ i, epochStartStepP5 n t_s L₀ ξ cs z ≤ i ∧ i < epochEndStepP5 n t_s L₀ ξ cs z ∧
          isWhiteP5 n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ) (Finset.range (ec - 1)))
      dsimp only [Z_t, Z_w]; rw [Finset.card_range] at hc; omega
    let pickW : ℕ → ℕ := fun z => if h : z ∈ Z_w then Classical.choose (Finset.mem_filter.mp h).2 else 0
    have hW_le : (Z_w.image pickW).card ≤ whiteCountP5 n t_s L₀ ξ cs :=
      whiteCountP5_idx_ge cs _ fun i hi => by
        rcases Finset.mem_image.mp hi with ⟨z, hz, rfl⟩
        have hsp := Classical.choose_spec (Finset.mem_filter.mp hz).2
        have hz_ec : z < epochCountP5 n t_s L₀ ξ cs := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hz).1; dsimp [ec] at this; omega
        have heb := epochEndStepP5_bounds hz_ec
        simp only [pickW, hz, ↓reduceDIte]
        exact ⟨lt_of_lt_of_le hsp.2.1 heb.2.1, hsp.2.2⟩
    have hW_card : Z_w.card = (Z_w.image pickW).card := (Finset.card_image_of_injOn fun z₁ hz₁ z₂ hz₂ heq => by
      have h1 := Classical.choose_spec (Finset.mem_filter.mp hz₁).2
      have h2 := Classical.choose_spec (Finset.mem_filter.mp hz₂).2
      have hpw1 : pickW z₁ = Classical.choose (Finset.mem_filter.mp hz₁).2 := by dsimp [pickW]; exact dite_eq_left hz₁
      have hpw2 : pickW z₂ = Classical.choose (Finset.mem_filter.mp hz₂).2 := by dsimp [pickW]; exact dite_eq_left hz₂
      have heq' : Classical.choose (Finset.mem_filter.mp hz₁).2 = Classical.choose (Finset.mem_filter.mp hz₂).2 :=
        hpw1.symm.trans (heq.trans hpw2)
      rcases lt_trichotomy z₁ z₂ with hlt | rfl | hgt
      · have hz2_ec : z₂ < epochCountP5 n t_s L₀ ξ cs := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hz₂).1; dsimp [ec] at this; omega
        have := @epoch_order_p5 n t_s L₀ ξ cs z₁ z₂ hlt hz2_ec; omega
      · rfl
      · have hz1_ec : z₁ < epochCountP5 n t_s L₀ ξ cs := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hz₁).1; dsimp [ec] at this; omega
        have := @epoch_order_p5 n t_s L₀ ξ cs z₂ z₁ hgt hz1_ec; omega).symm
    let pickT : ℕ → ℕ := fun z => epochEndStepP5 n t_s L₀ ξ cs z - 1
    have hT_le : (Z_t.image pickT).card ≤ triangleExitCountP5 n t_s L₀ ξ cs :=
      triangleExitCountP5_idx_ge cs _ fun i hi => by
        rcases Finset.mem_image.mp hi with ⟨z, hz, rfl⟩
        have hsd := Finset.mem_sdiff.mp hz
        exact (h_choice z (Finset.mem_range.mp hsd.1)).resolve_left fun hex => hsd.2 (Finset.mem_filter.mpr ⟨hsd.1, hex⟩)
    have hT_card : Z_t.card = (Z_t.image pickT).card := (Finset.card_image_of_injOn fun z₁ hz₁ z₂ hz₂ heq => by
      have hz1 : z₁ < ec - 1 := Finset.mem_range.mp (Finset.mem_sdiff.mp hz₁).1
      have hz2 : z₂ < ec - 1 := Finset.mem_range.mp (Finset.mem_sdiff.mp hz₂).1
      have hb1 := epochEndStepP5_bounds (by omega : z₁ < ec); have hb2 := epochEndStepP5_bounds (by omega : z₂ < ec)
      rcases lt_trichotomy z₁ z₂ with hlt | rfl | hgt
      · have := epoch_order_p5 hlt (by omega : z₂ < ec); dsimp [pickT] at heq; omega
      · rfl
      · have := epoch_order_p5 hgt (by omega : z₁ < ec); dsimp [pickT] at heq; omega).symm
    omega

theorem epochStartStepP5_eq_of_isStart {n t_s L₀ : ℕ} {ξ : ZMod (5 ^ n)} {cs : List ℕ}
    {z j : ℕ} (hj : j < cs.length) (hstart : isEpochStartAtP5 n t_s L₀ ξ z (cs.take j) = true) :
    z < epochCountP5 n t_s L₀ ξ cs ∧ epochStartStepP5 n t_s L₀ ξ cs z = j := by
  have hst := hstart; unfold isEpochStartAtP5 at hst; simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
  have hinc : (runEpochTrkP5 n t_s L₀ ξ (cs.take (j + 1))).epCount = z + 1 := by
    rw [List.take_succ_eq_append_getElem hj, runEpochTrkP5_append, List.foldl_cons, List.foldl_nil]
    dsimp [stepEpochTrkP5]; simp [hst.1.1, hst.1.2, hst.2]
  have hmono := runEpochTrkP5_epCount_mono (n := n) (t_s := t_s) (L₀ := L₀) (ξ := ξ) (cs := cs) (by omega : j + 1 ≤ cs.length)
  have hz_ec : z < epochCountP5 n t_s L₀ ξ cs := by change z < (runEpochTrkP5 n t_s L₀ ξ cs).epCount; rw [← List.take_length (l := cs)]; omega
  refine ⟨hz_ec, ?_⟩
  have hsp := epochStartStepP5_spec hz_ec; set s := epochStartStepP5 n t_s L₀ ξ cs z
  rcases lt_trichotomy s j with hlt | rfl | hgt
  · have ht : cs.take j = cs.take s ++ (cs.take j).drop s := by have h := (List.take_append_drop s (cs.take j)).symm; rwa [List.take_take, Nat.min_eq_left hlt.le] at h
    have hf := isEpochStartAtP5_unique n t_s L₀ ξ z (cs.take s) ((cs.take j).drop s) hsp.2 fun he => by have := congrArg List.length he; simp [List.length_drop, List.length_take] at this; omega
    rw [← ht, hstart] at hf; cases hf
  · rfl
  · have ht : cs.take s = cs.take j ++ (cs.take s).drop j := by have h := (List.take_append_drop j (cs.take s)).symm; rwa [List.take_take, Nat.min_eq_left hgt.le] at h
    have hf := isEpochStartAtP5_unique n t_s L₀ ξ z (cs.take j) ((cs.take s).drop j) hstart fun he => by have := congrArg List.length he; simp [List.length_drop, List.length_take] at this; omega
    rw [← ht, hsp.2] at hf; cases hf

theorem runEpochTrkP5_not_clear_spec {n t_s L₀ : ℕ} {ξ : ZMod (5 ^ n)} {cs : List ℕ}
    (k : ℕ) (hk : k ≤ cs.length) (hnclr : trkClear (runEpochTrkP5 n t_s L₀ ξ (cs.take k)) = false) :
    0 < (runEpochTrkP5 n t_s L₀ ξ (cs.take k)).epCount ∧
      let z := (runEpochTrkP5 n t_s L₀ ξ (cs.take k)).epCount - 1
      z < epochCountP5 n t_s L₀ ξ cs ∧
        (runEpochTrkP5 n t_s L₀ ξ (cs.take k)).curWall = some (epochWallP5 n t_s L₀ ξ cs z) ∧
        epochStartStepP5 n t_s L₀ ξ cs z < k ∧
        k ≤ epochEndStepP5 n t_s L₀ ξ cs z := by
  induction k with
  | zero => simp [runEpochTrkP5, initEpochTrk, trkClear] at hnclr
  | succ k ih =>
    have hk_lt : k < cs.length := by omega
    have htake : cs.take (k + 1) = cs.take k ++ [cs[k]] := List.take_succ_eq_append_getElem hk_lt
    set st := runEpochTrkP5 n t_s L₀ ξ (cs.take k)
    rw [htake, runEpochTrkP5_append, List.foldl_cons, List.foldl_nil] at hnclr ⊢
    change trkClear (stepEpochTrkP5 n t_s ξ st cs[k]) = false at hnclr
    change 0 < (stepEpochTrkP5 n t_s ξ st cs[k]).epCount ∧ _
    have hst_steps : st.steps = k := (runEpochTrkP5_steps n t_s L₀ ξ (cs.take k)).trans (List.length_take_of_le (by omega))
    have hst_curL : st.curL = L₀ + 2 + (cs.take k).sum := runEpochTrkP5_curL n t_s L₀ ξ (cs.take k)
    have hcurL_next : (stepEpochTrkP5 n t_s ξ st cs[k]).curL = L₀ + 2 + (cs.take (k + 1)).sum := by
      rw [htake, List.sum_append, List.sum_singleton]; dsimp [stepEpochTrkP5]; omega
    by_cases hclr : trkClear st = true
    · by_cases hblk : isBlackP5 n (n - (t_s + 2 * st.steps)) st.curL ξ
      · have his : isEpochStartAtP5 n t_s L₀ ξ st.epCount (cs.take k) = true := by
          unfold isEpochStartAtP5; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hclr, hblk⟩, rfl⟩
        rcases epochStartStepP5_eq_of_isStart hk_lt his with ⟨hz_ec, hsz_eq⟩
        have hstep_ep : (stepEpochTrkP5 n t_s ξ st cs[k]).epCount = st.epCount + 1 := by dsimp [stepEpochTrkP5]; simp [hclr, hblk]
        have hstep_wall : (stepEpochTrkP5 n t_s ξ st cs[k]).curWall = some (epochWallP5 n t_s L₀ ξ cs st.epCount) := by
          rw [hst_steps, hst_curL] at hblk; dsimp [stepEpochTrkP5, epochWallP5]; simp only [hclr, hst_steps, hst_curL, hblk, decide_true, Bool.and_self, ↓reduceIte, hsz_eq]
        have hle_w : L₀ + 2 + (cs.take (k + 1)).sum ≤ epochWallP5 n t_s L₀ ξ cs st.epCount := by
          dsimp [trkClear] at hnclr; rw [hstep_wall, hcurL_next] at hnclr; simp only [decide_eq_false_iff_not, not_lt] at hnclr; exact hnclr
        have heb := epochEndStepP5_bounds hz_ec
        have hk1_le : k + 1 ≤ epochEndStepP5 n t_s L₀ ξ cs st.epCount := by
          by_contra hnot; have hek : epochEndStepP5 n t_s L₀ ξ cs st.epCount = k := by omega
          have hwl := heb.2.2.2 (by omega); rw [hek] at hwl; rw [htake, List.sum_append, List.sum_singleton] at hle_w; omega
        rw [hstep_ep, Nat.add_sub_cancel]; exact ⟨Nat.zero_lt_succ _, hz_ec, hstep_wall, by omega, hk1_le⟩
      · have : trkClear (stepEpochTrkP5 n t_s ξ st cs[k]) = true := by
          dsimp [trkClear, stepEpochTrkP5]; simp only [hblk, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          change (match (if trkClear st = true then none else st.curWall) with | none => true | some w => decide (w < st.curL + cs[k])) = true; simp only [hclr, ↓reduceIte]
        rw [this] at hnclr; cases hnclr
    · have hclr_f : trkClear st = false := Bool.eq_false_iff.mpr hclr
      rcases ih (by omega) hclr_f with ⟨hep0, hz_ec, hw_st, hs_lt, hk_le⟩
      have hstep_eq : (stepEpochTrkP5 n t_s ξ st cs[k]).epCount = st.epCount ∧ (stepEpochTrkP5 n t_s ξ st cs[k]).curWall = st.curWall := by dsimp [stepEpochTrkP5]; simp [hclr_f]
      have hle_w : L₀ + 2 + (cs.take (k + 1)).sum ≤ epochWallP5 n t_s L₀ ξ cs (st.epCount - 1) := by
        dsimp [trkClear] at hnclr; rw [hstep_eq.2, hw_st, hcurL_next] at hnclr; simp only [decide_eq_false_iff_not, not_lt] at hnclr; exact hnclr
      have heb := epochEndStepP5_bounds hz_ec
      have hk1_le : k + 1 ≤ epochEndStepP5 n t_s L₀ ξ cs (st.epCount - 1) := by
        by_contra hnot; have hek : epochEndStepP5 n t_s L₀ ξ cs (st.epCount - 1) = k := by omega
        have hwl := heb.2.2.2 (by omega); rw [hek] at hwl; rw [htake, List.sum_append, List.sum_singleton] at hle_w; omega
      rw [hstep_eq.1, hstep_eq.2]; exact ⟨hep0, hz_ec, hw_st, by omega, hk1_le⟩

private theorem mem_epoch_cover_p5 {n t_s L₀ : ℕ} {ξ : ZMod (5 ^ n)} {cs : List ℕ}
    (htm : t_s + 2 * cs.length + 11 ≤ n) {i : ℕ} (hi_len : i < cs.length)
    (hinw : ¬ isWhiteP5 n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ) :
    ∃ z < epochCountP5 n t_s L₀ ξ cs, epochStartStepP5 n t_s L₀ ξ cs z ≤ i ∧ i < epochEndStepP5 n t_s L₀ ξ cs z := by
  have hblk := (isBlackP5_or_isWhiteP5 (by omega) (Nat.sub_le _ _) ξ).resolve_right hinw
  set st := runEpochTrkP5 n t_s L₀ ξ (cs.take i)
  have hsteps : st.steps = i := (runEpochTrkP5_steps n t_s L₀ ξ (cs.take i)).trans (List.length_take_of_le (by omega))
  have hcurL : st.curL = L₀ + 2 + (cs.take i).sum := runEpochTrkP5_curL n t_s L₀ ξ (cs.take i)
  by_cases hclr : trkClear st = true
  · have his : isEpochStartAtP5 n t_s L₀ ξ st.epCount (cs.take i) = true := by
      unfold isEpochStartAtP5; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hclr, by rw [hsteps, hcurL]; exact hblk⟩, rfl⟩
    rcases epochStartStepP5_eq_of_isStart hi_len his with ⟨hz_ec, hsz⟩
    exact ⟨st.epCount, hz_ec, by omega, by have := (epochEndStepP5_bounds hz_ec).1; omega⟩
  · have hclr_f := Bool.eq_false_iff.mpr hclr
    rcases runEpochTrkP5_not_clear_spec i (by omega) hclr_f with ⟨_, hz_ec, hwall, hs_lt, hi_le⟩
    have hne : i ≠ epochEndStepP5 n t_s L₀ ξ cs (st.epCount - 1) := fun h_eq => by
      have hwl := (epochEndStepP5_bounds hz_ec).2.2.2 (lt_of_eq_of_lt h_eq.symm hi_len)
      change epochWallP5 n t_s L₀ ξ cs (st.epCount - 1) < L₀ + 2 + (cs.take (epochEndStepP5 n t_s L₀ ξ cs (st.epCount - 1))).sum at hwl
      rw [← h_eq] at hwl; dsimp [trkClear] at hclr_f; rw [hwall, hcurL] at hclr_f; simp only [decide_eq_false_iff_not, not_lt] at hclr_f; dsimp only [st] at hwl; omega
    exact ⟨st.epCount - 1, hz_ec, hs_lt.le, lt_of_le_of_ne hi_le hne⟩

theorem epoch_interval_covering_p5 {n t_s L₀ : ℕ} {ξ : ZMod (5 ^ n)} {cs : List ℕ}
    (htm : t_s + 2 * cs.length + 11 ≤ n) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ cs.length) :
    b - a ≤ whiteCountP5 n t_s L₀ ξ cs +
      ∑ z ∈ (Finset.range (epochCountP5 n t_s L₀ ξ cs)).filter
          (fun z => a < epochEndStepP5 n t_s L₀ ξ cs z ∧ epochStartStepP5 n t_s L₀ ξ cs z < b),
        (epochEndStepP5 n t_s L₀ ξ cs z - epochStartStepP5 n t_s L₀ ξ cs z) := by
  let I := Finset.Ico a b; let Iw := I.filter fun i => isWhiteP5 n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ; let Ie := I \ Iw
  let Z := (Finset.range (epochCountP5 n t_s L₀ ξ cs)).filter fun z => a < epochEndStepP5 n t_s L₀ ξ cs z ∧ epochStartStepP5 n t_s L₀ ξ cs z < b
  have hI_card : b - a = Iw.card + Ie.card := by
    have hc := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun i => isWhiteP5 n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ) I)
    dsimp only [Ie, Iw]; rw [Nat.card_Ico] at hc; omega
  have hIw_le : Iw.card ≤ whiteCountP5 n t_s L₀ ξ cs :=
    whiteCountP5_idx_ge cs Iw fun i hi => by
      rcases Finset.mem_filter.mp hi with ⟨hiI, hiw⟩; exact ⟨by have := Finset.mem_Ico.mp hiI; omega, hiw⟩
  have hIe_sub : Ie ⊆ Z.biUnion fun z => Finset.Ico (epochStartStepP5 n t_s L₀ ξ cs z) (epochEndStepP5 n t_s L₀ ξ cs z) := fun i hi => by
    rcases Finset.mem_sdiff.mp hi with ⟨hiI, hinw⟩
    have hib := Finset.mem_Ico.mp hiI
    rcases mem_epoch_cover_p5 htm (by omega) fun hw => hinw (Finset.mem_filter.mpr ⟨hiI, hw⟩) with ⟨z, hz_ec, hsz, hez⟩
    exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz_ec, by omega, by omega⟩, Finset.mem_Ico.mpr ⟨hsz, hez⟩⟩
  have hIe_le := (Finset.card_le_card hIe_sub).trans (Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl fun _ _ => Nat.card_Ico ..))
  dsimp only [Z] at hIe_le; omega

theorem epoch_gap_step_sum_bound_p5 {n t_s L₀ C_max : ℕ} {ξ : ZMod (5 ^ n)} {cs : List ℕ}
    (htm : t_s + 2 * cs.length + 11 ≤ n) (hsmall : HasSmallJumps C_max cs)
    {x y : ℕ} (hxy : x < y) (hy : y < epochCountP5 n t_s L₀ ξ cs) :
    epochWallP5 n t_s L₀ ξ cs x < L₀ + 2 + (cs.take (epochStartStepP5 n t_s L₀ ξ cs y)).sum ∧
      L₀ + 2 + (cs.take (epochStartStepP5 n t_s L₀ ξ cs y)).sum - epochWallP5 n t_s L₀ ξ cs x ≤
        (1 + whiteCountP5 n t_s L₀ ξ cs + (y - x)) * C_max +
          ∑ z ∈ Finset.Ioo x y, epochWidthP5 n t_s L₀ ξ cs z := by
  have hx := lt_trans hxy hy; have hord := epoch_order_p5 hxy hy
  have hebx := epochEndStepP5_bounds hx; have hsy_lt := (epochStartStepP5_spec hy).1
  set ex := epochEndStepP5 n t_s L₀ ξ cs x; set sy := epochStartStepP5 n t_s L₀ ξ cs y; set wx := epochWallP5 n t_s L₀ ξ cs x
  have hwx_lt_ex := hebx.2.2.2 (by omega)
  have hico_xy := sum_take_sub_eq_sum_ico cs hord (by omega)
  have h_exit_x : L₀ + 2 + (cs.take ex).sum - wx ≤ C_max := by
    have he1 : cs.take ex = cs.take (ex - 1) ++ [cs[ex - 1]] := by
      simpa [show ex - 1 + 1 = ex by omega] using List.take_succ_eq_append_getElem (i := ex - 1) (l := cs) (by omega)
    have hcs_le := hsmall _ (List.getElem_mem (l := cs) (n := ex - 1) (by omega))
    have hex1_le : L₀ + 2 + (cs.take (ex - 1)).sum ≤ wx := by
      by_cases hc : ex - 1 = epochStartStepP5 n t_s L₀ ξ cs x
      · rw [hc]; change L₀ + 2 + (cs.take _).sum ≤ (L₀ + 2 + (cs.take _).sum) + epochWidthP5 _ _ _ _ _ _; omega
      · exact hebx.2.2.1 (ex - 1) (by omega) (by omega)
    rw [he1, List.sum_append, List.sum_singleton] at hwx_lt_ex ⊢; omega
  let I := Finset.Ico ex sy
  let Iw := I.filter fun i => isWhiteP5 n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ
  let Ie := I \ Iw; let Z := Finset.Ioo x y
  have hIe_sub : Ie ⊆ Z.biUnion fun z => Finset.Ico (epochStartStepP5 n t_s L₀ ξ cs z) (epochEndStepP5 n t_s L₀ ξ cs z) := fun i hi => by
    rcases Finset.mem_sdiff.mp hi with ⟨hiI, hinw⟩; have hib := Finset.mem_Ico.mp hiI
    rcases mem_epoch_cover_p5 htm (by omega) fun hw => hinw (Finset.mem_filter.mpr ⟨hiI, hw⟩) with ⟨z, hz_ec, hsz, hez⟩
    have hxz : x < z := by
      by_contra hzx; rcases eq_or_lt_of_le (Nat.not_lt.mp hzx) with rfl | hltz
      · omega
      · have := epoch_order_p5 hltz hx; omega
    have hzy : z < y := by
      by_contra hyz; rcases eq_or_lt_of_le (Nat.not_lt.mp hyz) with rfl | hltz
      · omega
      · have := epoch_order_p5 hltz hz_ec; have := (epochEndStepP5_bounds hy).1; omega
    exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_Ioo.mpr ⟨hxz, hzy⟩, Finset.mem_Ico.mpr ⟨hsz, hez⟩⟩
  have hIw_sum : ∑ i ∈ Iw, cs[i]! ≤ whiteCountP5 n t_s L₀ ξ cs * C_max :=
    (Finset.sum_le_sum fun i hi => by
      have hib := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
      rw [getElem!_pos cs i (by omega)]; exact hsmall _ (List.getElem_mem _)).trans
      (by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right C_max (whiteCountP5_idx_ge cs Iw fun i hi =>
        ⟨by have := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1; omega, (Finset.mem_filter.mp hi).2⟩))
  have hz_sum : ∀ z ∈ Z, ∑ i ∈ Finset.Ico (epochStartStepP5 n t_s L₀ ξ cs z) (epochEndStepP5 n t_s L₀ ξ cs z), cs[i]! ≤
      epochWidthP5 n t_s L₀ ξ cs z + C_max := fun z hz => by
    have hz_oo := Finset.mem_Ioo.mp hz; have hz_ec := lt_trans hz_oo.2 hy; have heb := epochEndStepP5_bounds hz_ec
    have := epoch_order_p5 hz_oo.2 hy; rw [← (sum_take_sub_eq_sum_ico cs heb.1.le heb.2.1).2]
    set sz := epochStartStepP5 n t_s L₀ ξ cs z; set ez := epochEndStepP5 n t_s L₀ ξ cs z
    have he1 : cs.take ez = cs.take (ez - 1) ++ [cs[ez - 1]] := by
      simpa [show ez - 1 + 1 = ez by omega] using List.take_succ_eq_append_getElem (i := ez - 1) (l := cs) (by omega)
    have hcs_le := hsmall _ (List.getElem_mem (l := cs) (n := ez - 1) (by omega))
    have hez1_le : (cs.take (ez - 1)).sum ≤ (cs.take sz).sum + epochWidthP5 n t_s L₀ ξ cs z := by
      by_cases hc : ez - 1 = sz
      · rw [hc]; omega
      · have := heb.2.2.1 (ez - 1) (by omega) (by omega)
        have hweq : epochWallP5 n t_s L₀ ξ cs z = L₀ + 2 + (cs.take sz).sum + epochWidthP5 n t_s L₀ ξ cs z := rfl; omega
    rw [he1, List.sum_append, List.sum_singleton]; omega
  have hIe_sum : ∑ i ∈ Ie, cs[i]! ≤ (∑ z ∈ Z, epochWidthP5 n t_s L₀ ξ cs z) + Z.card * C_max :=
    ((Finset.sum_le_sum_of_subset hIe_sub).trans (finset_sum_biUnion_le_nat Z _ _)).trans
      ((Finset.sum_le_sum hz_sum).trans_eq (by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]))
  have hI_split : ∑ i ∈ I, cs[i]! = ∑ i ∈ Iw, cs[i]! + ∑ i ∈ Ie, cs[i]! := by
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  have hZ_card : Z.card ≤ y - x := by dsimp [Z]; rw [Nat.card_Ioo]; omega
  refine ⟨by omega, ?_⟩
  have hle_total : (cs.take sy).sum - (cs.take ex).sum ≤
      (whiteCountP5 n t_s L₀ ξ cs + (y - x)) * C_max + ∑ z ∈ Z, epochWidthP5 n t_s L₀ ξ cs z := by
    nlinarith [hico_xy.2, hI_split, hIw_sum, hIe_sum, Nat.mul_le_mul_right C_max hZ_card]
  have hadd : L₀ + 2 + (cs.take sy).sum - wx = (L₀ + 2 + (cs.take ex).sum - wx) + ((cs.take sy).sum - (cs.take ex).sum) := by omega
  rw [hadd]; calc _ ≤ C_max + ((whiteCountP5 n t_s L₀ ξ cs + (y - x)) * C_max + ∑ z ∈ Z, epochWidthP5 n t_s L₀ ξ cs z) := Nat.add_le_add h_exit_x hle_total
    _ = _ := by ring

def epochGapP5 (n t_s L₀ C_max : ℕ) (ξ : ZMod (5 ^ n)) (cs : List ℕ) (x y : ℕ) : ℕ :=
  (L₀ + 2 + (cs.take (epochStartStepP5 n t_s L₀ ξ cs y)).sum - epochWallP5 n t_s L₀ ξ cs x) / C_max + 1

theorem epochGapP5_spec {n t_s L₀ C_max : ℕ} {ξ : ZMod (5 ^ n)} {cs : List ℕ}
    (hC1 : 1 ≤ C_max) (htm : t_s + 2 * cs.length + 11 ≤ n) (hsmall : HasSmallJumps C_max cs)
    {x y : ℕ} (hxy : x < y) (hy : y < epochCountP5 n t_s L₀ ξ cs) :
    L₀ + 2 + (cs.take (epochStartStepP5 n t_s L₀ ξ cs y)).sum - epochWallP5 n t_s L₀ ξ cs x ≤
        C_max * epochGapP5 n t_s L₀ C_max ξ cs x y ∧
      epochGapP5 n t_s L₀ C_max ξ cs x y ≤
        2 + whiteCountP5 n t_s L₀ ξ cs + epochCountP5 n t_s L₀ ξ cs +
          ∑ z ∈ Finset.Ioo x y, epochWidthP5 n t_s L₀ ξ cs z := by
  have hgb := epoch_gap_step_sum_bound_p5 htm hsmall hxy hy
  set gap := L₀ + 2 + (cs.take (epochStartStepP5 n t_s L₀ ξ cs y)).sum - epochWallP5 n t_s L₀ ξ cs x
  have hlt_div : gap < (gap / C_max + 1) * C_max := by
    have h := Nat.lt_div_mul_add (a := gap) (by omega : 0 < C_max); ring_nf at h ⊢; omega
  have hq : gap / C_max ≤ 1 + whiteCountP5 n t_s L₀ ξ cs + (y - x) + ∑ z ∈ Finset.Ioo x y, epochWidthP5 n t_s L₀ ξ cs z := by
    set S := 1 + whiteCountP5 n t_s L₀ ξ cs + (y - x); set W := ∑ z ∈ Finset.Ioo x y, epochWidthP5 n t_s L₀ ξ cs z
    exact (Nat.mul_le_mul_right_iff hC1).mp (by
      calc (gap / C_max) * C_max ≤ gap := by have := Nat.div_mul_le_self gap C_max; omega
        _ ≤ S * C_max + W := hgb.2
        _ ≤ S * C_max + W * C_max := by have := Nat.le_mul_of_pos_right W hC1; omega
        _ = (S + W) * C_max := by ring)
  exact ⟨by dsimp [epochGapP5]; rw [mul_comm C_max]; exact hlt_div.le, by dsimp [epochGapP5, gap] at hq ⊢; omega⟩

theorem stage_pigeonhole_good_pair_p5 {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512)
    {N t_s L₀ m_s k_s R_stage B_skip C_max S_log L₂ u_star : ℕ}
    {ξ : ZMod (5 ^ N)} (hξ : ¬ 5 ∣ ξ.val)
    {cs : List ℕ} (hlen : cs.length = m_s) (h2 : ∀ c ∈ cs, 2 ≤ c)
    (hkt : t_s + k_s = N) (hms_eq : m_s = (99 * k_s) / 200) (hk_big : 20000 ≤ k_s)
    (hL2 : 2 ≤ L₂) (hC1 : 1 ≤ C_max) (hS1 : 1 ≤ S_log)
    (h_white : whiteCountP5 N t_s L₀ ξ cs < R_stage)
    (h_tri : triangleExitCountP5 N t_s L₀ ξ cs < 2 + 2 * R_stage + B_skip)
    (h_small : HasSmallJumps C_max cs) (h_sub : SubintervalGoodQ0 q₀ L₂ m_s cs)
    (K_ep B : ℕ) (hKep_eq : K_ep = 4 + 4 * R_stage + B_skip) (hB_eq : B = 16 * K_ep * C_max * S_log)
    (hu_gt : 32 * K_ep < u_star ^ 2)
    (hm_thresh : K_ep * ((treeThresh B u_star) ^ 2 + 1) ≤ m_s / 200)
    (hdev_thresh : (Nat.sqrt m_s : ℝ) * (L₂ : ℝ) + ((C_max + 6) * L₂ ^ 3 : ℝ) ≤ (k_s : ℝ) / 100) :
    ∃ x y, x < y ∧ y < epochCountP5 N t_s L₀ ξ cs ∧ epochCountP5 N t_s L₀ ξ cs ≤ K_ep ∧
      AbstractLogGoodPair B C_max S_log (epochWidthP5 N t_s L₀ ξ cs) (epochGapP5 N t_s L₀ C_max ξ cs) x y := by
  have htm : t_s + 2 * cs.length + 11 ≤ N := by omega
  have hec_le_K : epochCountP5 N t_s L₀ ξ cs ≤ K_ep := by
    have := epochCountP5_le_one_add_white_add_tri (L₀ := L₀) hξ cs htm; omega
  set W₀ : ℕ := treeThresh B u_star; set A_l : ℕ := m_s / 100
  have hcov_l := @epoch_interval_covering_p5 N t_s L₀ ξ cs htm 0 A_l (Nat.zero_le _) (by omega)
  let S_l := (Finset.range (epochCountP5 N t_s L₀ ξ cs)).filter fun z => 0 < epochEndStepP5 N t_s L₀ ξ cs z ∧ epochStartStepP5 N t_s L₀ ξ cs z < A_l
  have hex_l : ∃ l ∈ S_l, W₀ ^ 2 ≤ epochWidthP5 N t_s L₀ ξ cs l := by
    by_contra hnot; push Not at hnot
    have hsum := (Finset.sum_le_sum fun z hz => (epoch_width_step_bound_p5 h2 (Finset.mem_range.mp (Finset.mem_filter.mp hz).1)).trans
      (by have := hnot z hz; omega : epochWidthP5 N t_s L₀ ξ cs z + 1 ≤ W₀ ^ 2)).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
    have h2m := Nat.mul_le_mul_right (W₀ ^ 2) ((Finset.card_le_card (Finset.filter_subset (fun z => 0 < epochEndStepP5 N t_s L₀ ξ cs z ∧ epochStartStepP5 N t_s L₀ ξ cs z < A_l) _)).trans ((Finset.card_range _).le.trans hec_le_K))
    have : K_ep * W₀ ^ 2 + K_ep ≤ m_s / 200 := by dsimp [W₀]; linarith [hm_thresh]
    dsimp only [A_l, S_l] at hcov_l hsum h2m; omega
  rcases hex_l with ⟨l, hl_mem, hdl⟩
  have hl_ec := Finset.mem_range.mp (Finset.mem_filter.mp hl_mem).1; have hl_s_lt := (Finset.mem_filter.mp hl_mem).2.2
  have ⟨hμ_lo, hμ_hi⟩ := mu2_bounds_p5 hlo hhi
  have hdev_r : ∀ {i j : ℕ}, i ≤ j → j ≤ m_s → |(((cs.drop i).take (j - i)).sum : ℝ) - (2 / (1 - q₀)) * ((j - i : ℕ) : ℝ)| ≤ (k_s : ℝ) / 100 := fun {i j} hij hj => by
    have hda := subinterval_dev_all_q0 hlo hhi h_small h_sub hij hj; have hsq : (Nat.sqrt (j - i) : ℝ) ≤ (Nat.sqrt m_s : ℝ) := by exact_mod_cast Nat.sqrt_le_sqrt (by omega)
    nlinarith [Nat.cast_nonneg (α := ℝ) L₂]
  set sl := epochStartStepP5 N t_s L₀ ξ cs l; set kl := N - (t_s + 2 * sl); set Ll := L₀ + 2 + (cs.take sl).sum
  have h3dl := black_pointVal2P5_three_lt_seven_k (by omega : 1 ≤ kl) (by omega : kl ≤ N) hξ (l := Ll); set j_r : ℕ := (99 * m_s) / 100
  have hwl_lt_jr : epochWallP5 N t_s L₀ ξ cs l < L₀ + 2 + (cs.take j_r).sum := by
    have hsl_d := hdev_r (Nat.zero_le sl) (by omega); have hjr_d := hdev_r (Nat.zero_le j_r) (by omega); simp only [List.drop_zero, Nat.sub_zero] at hsl_d hjr_d
    have hsl_r : (sl : ℝ) ≤ (k_s : ℝ) / 200 := by linarith [show (200 : ℝ) * (sl : ℝ) ≤ (k_s : ℝ) by exact_mod_cast (by omega : 200 * sl ≤ k_s)]
    have hdl_r : (pointVal2P5 N kl Ll ξ : ℝ) ≤ 7 * (k_s : ℝ) / 3 := by linarith [show 3 * (pointVal2P5 N kl Ll ξ : ℝ) ≤ 7 * (k_s : ℝ) by exact_mod_cast (by omega : 3 * pointVal2P5 N kl Ll ξ ≤ 7 * k_s)]
    have hjr_r : 194 * (k_s : ℝ) ≤ 400 * (j_r : ℝ) := by exact_mod_cast (by omega : 194 * k_s ≤ 400 * j_r)
    have hlt_r : ((cs.take sl).sum : ℝ) + (pointVal2P5 N kl Ll ξ : ℝ) < ((cs.take j_r).sum : ℝ) := by
      have := (abs_le.mp hsl_d).2; have := (abs_le.mp hjr_d).1; nlinarith [show (0 : ℝ) < (k_s : ℝ) by exact_mod_cast (by omega : 0 < k_s)]
    have hlt_n : (cs.take sl).sum + pointVal2P5 N kl Ll ξ < (cs.take j_r).sum := by exact_mod_cast hlt_r
    change Ll + pointVal2P5 N kl Ll ξ < L₀ + 2 + (cs.take j_r).sum; omega
  have hel_le_jr : epochEndStepP5 N t_s L₀ ξ cs l ≤ j_r := by
    unfold epochEndStepP5; dsimp only
    set E := (Finset.range (cs.length + 1)).filter fun j => sl < j ∧ (epochWallP5 N t_s L₀ ξ cs l < L₀ + 2 + (cs.take j).sum ∨ j = cs.length)
    have hjr_mem : j_r ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by dsimp [j_r, A_l] at hl_s_lt ⊢; omega, Or.inl hwl_lt_jr⟩
    simp only [show E.Nonempty from ⟨j_r, hjr_mem⟩, ↓reduceDIte]; exact Finset.min'_le E j_r hjr_mem
  have hcov_r := @epoch_interval_covering_p5 N t_s L₀ ξ cs htm (epochEndStepP5 N t_s L₀ ξ cs l) cs.length (by omega) le_rfl
  let S_r := (Finset.range (epochCountP5 N t_s L₀ ξ cs)).filter fun z => epochEndStepP5 N t_s L₀ ξ cs l < epochEndStepP5 N t_s L₀ ξ cs z ∧ epochStartStepP5 N t_s L₀ ξ cs z < cs.length
  have hex_r : ∃ r ∈ S_r, W₀ ≤ epochWidthP5 N t_s L₀ ξ cs r := by
    by_contra hnot; push Not at hnot
    have hsum := (Finset.sum_le_sum fun z hz => (epoch_width_step_bound_p5 h2 (Finset.mem_range.mp (Finset.mem_filter.mp hz).1)).trans
      (by have := hnot z hz; omega : epochWidthP5 N t_s L₀ ξ cs z + 1 ≤ W₀)).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
    have h2m := Nat.mul_le_mul ((Finset.card_le_card (Finset.filter_subset (fun z => epochEndStepP5 N t_s L₀ ξ cs l < epochEndStepP5 N t_s L₀ ξ cs z ∧ epochStartStepP5 N t_s L₀ ξ cs z < cs.length) _)).trans ((Finset.card_range _).le.trans hec_le_K)) (Nat.le_self_pow (by decide : 2 ≠ 0) W₀)
    have : K_ep * W₀ ^ 2 + K_ep ≤ m_s / 200 := by dsimp [W₀]; linarith [hm_thresh]
    dsimp only [j_r] at hel_le_jr; omega
  rcases hex_r with ⟨r, hr_mem, hdr⟩; have hr_ec := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1
  have hl_lt_r : l < r := by
    by_contra hnot; rcases eq_or_lt_of_le (Nat.not_lt.mp hnot) with rfl | hrl
    · exact Nat.lt_irrefl _ (Finset.mem_filter.mp hr_mem).2.1
    · have := @epoch_order_p5 N t_s L₀ ξ cs r l hrl hl_ec; have := (epochEndStepP5_bounds hr_ec).1; have := (Finset.mem_filter.mp hr_mem).2.1; have := (epochEndStepP5_bounds hl_ec).1; omega
  have hKgap_eq : B = 8 * (2 * K_ep) * C_max * S_log := by rw [hB_eq]; ring
  dsimp [W₀] at hdl hdr; rw [hKgap_eq] at hdl hdr ⊢
  rcases abstract_good_pair_exists (2 * K_ep) C_max S_log (by omega) hC1 hS1 (epochWidthP5 N t_s L₀ ξ cs) (epochGapP5 N t_s L₀ C_max ξ cs) (epochCountP5 N t_s L₀ ξ cs - 1) u_star
    (by omega) (by omega) (fun a b hab hb => by have := epochGapP5_spec hC1 htm h_small hab (by omega : b < epochCountP5 N t_s L₀ ξ cs); omega)
    (by omega) l r hl_lt_r (by omega) hdl hdr with ⟨x, y, _, hxy, hy_le, hgood⟩
  exact ⟨x, y, hxy, by omega, hec_le_K, hgood⟩

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7P5Epoch.lean | Approved | 2026-12-28 -/
