/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.FreeDepthBridgeForcingAndWitnessBase

/-!
# Bottom-Up Unique-Lift Decoder & Exceptional-Set Cardinality Bound (`#609` Base 3B)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`) Theorem 3B
(`bottom_up_unique_lift_card_bound`): explicit bottom-up decoder surjection onto
`freeExceptionalSet L K` yielding
`(freeExceptionalSet L K).card ≤ 2^10 * ∑_{j ≤ K} choose M j * 2^(6 * j) * choose (L + j + 1) (j + 1)`
for every `L ≥ 8` and `K : ℕ`, where `M = (freeDepthList L).length`.
-/

namespace CollatzAnalytic.FreeDepthUniqueLiftCardBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.PascalPhysicalSupermartingaleAndQuietForcingBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.SturmianFreeDepthDiamondSupermartingaleBase
open CollatzAnalytic.FreeDepthBridgeForcingAndWitnessBase

/-- Set of all odd frequencies `r < 2^L` with at most `K` `h = 6`-loud free-depth diamonds. -/
def freeExceptionalSet (L K : ℕ) : Finset (ZMod (2 ^ L)) :=
  (((Finset.range (2 ^ L)).filter (fun r => Odd r ∧ minLoudFree6 r 0 0 L ≤ K)).image
    (fun r : ℕ => (r : ZMod (2 ^ L))))


private def botRank {M : ℕ} (loud : Finset (Fin M)) (idx : ℕ) : ℕ :=
  ((Finset.range idx).filter (fun j =>
    if hj : j < M then
      (⟨j, hj⟩ : Fin M) ∉ loud ∧
      (j + 1 = M ∨ ∃ h1 : j + 1 < M, (⟨j + 1, h1⟩ : Fin M) ∈ loud)
    else False)).card

/-- Number of unforced edges strictly below `pos` (`k ∈ loud ∨ k + 1 ∈ loud`). -/
private def edgeRank {M : ℕ} (loud : Finset (Fin M)) (idx : ℕ) : ℕ :=
  ((Finset.range idx).filter (fun k =>
    (∃ hk : k < M, (⟨k, hk⟩ : Fin M) ∈ loud) ∨
    (∃ hk1 : k + 1 < M, (⟨k + 1, hk1⟩ : Fin M) ∈ loud))).card

private lemma botRank_lt {M j : ℕ} (loud : Finset (Fin M)) (hj : j < M)
    (hb : (⟨j, hj⟩ : Fin M) ∉ loud ∧
      (j + 1 = M ∨ ∃ h1 : j + 1 < M, (⟨j + 1, h1⟩ : Fin M) ∈ loud)) :
    botRank loud j < loud.card + 1 := by
  set S := (Finset.range (j + 1)).filter (fun i =>
    if hi : i < M then
      (⟨i, hi⟩ : Fin M) ∉ loud ∧
      (i + 1 = M ∨ ∃ h1 : i + 1 < M, (⟨i + 1, h1⟩ : Fin M) ∈ loud)
    else False)
  have hS_le : S.card ≤ loud.card + 1 := by
    let mapFn : ℕ → Fin M := fun i =>
      if h1 : i + 1 < M then ⟨i + 1, h1⟩ else ⟨0, by omega⟩
    have hsub : S ⊆ insert (M - 1) (loud.image (fun x => x.val - 1)) := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨_, hcond⟩
      split_ifs at hcond with hiM
      · rcases hcond.2 with he | ⟨h1, hm⟩
        · exact Finset.mem_insert.mpr (Or.inl (by omega))
        · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨i + 1, h1⟩, hm, by simp⟩)
    calc S.card ≤ (insert (M - 1) (loud.image (fun x => x.val - 1))).card := Finset.card_le_card hsub
      _ ≤ (loud.image (fun x => x.val - 1)).card + 1 := Finset.card_insert_le _ _
      _ ≤ loud.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
  have hlt : botRank loud j < S.card := by
    unfold botRank
    have hS_eq : S = insert j ((Finset.range j).filter (fun i =>
      if hi : i < M then
        (⟨i, hi⟩ : Fin M) ∉ loud ∧
        (i + 1 = M ∨ ∃ h1 : i + 1 < M, (⟨i + 1, h1⟩ : Fin M) ∈ loud)
      else False)) := by
      dsimp only [S]
      rw [Finset.range_add_one, Finset.filter_insert]
      simp [hj, hb]
    rw [hS_eq, Finset.card_insert_of_notMem (by simp)]
    omega
  exact lt_of_lt_of_le hlt hS_le

private lemma edgeRank_lt {M k : ℕ} (loud : Finset (Fin M)) (hk1 : k + 1 < M)
    (he : (⟨k, by omega⟩ : Fin M) ∈ loud ∨ (⟨k + 1, hk1⟩ : Fin M) ∈ loud) :
    edgeRank loud k < 2 * loud.card := by
  set S := (Finset.range (k + 1)).filter (fun i =>
    (∃ hi : i < M, (⟨i, hi⟩ : Fin M) ∈ loud) ∨
    (∃ hi1 : i + 1 < M, (⟨i + 1, hi1⟩ : Fin M) ∈ loud))
  have hsub : S ⊆ loud.image Fin.val ∪ loud.image (fun x => x.val - 1) := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨hiM, hm⟩ | ⟨hi1M, hm⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨i, hiM⟩, hm, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨i + 1, hi1M⟩, hm, by simp⟩)
  have hS_le : S.card ≤ 2 * loud.card := by
    calc S.card ≤ (loud.image Fin.val ∪ loud.image (fun x => x.val - 1)).card :=
          Finset.card_le_card hsub
      _ ≤ (loud.image Fin.val).card + (loud.image (fun x => x.val - 1)).card :=
          Finset.card_union_le _ _
      _ ≤ loud.card + loud.card := Nat.add_le_add
            (Finset.card_image_le (s := loud) (f := Fin.val))
            (Finset.card_image_le (s := loud) (f := fun x => x.val - 1))
      _ = 2 * loud.card := by ring
  have hlt : edgeRank loud k < S.card := by
    unfold edgeRank
    have hS_eq : S = insert k ((Finset.range k).filter (fun i =>
      (∃ hi : i < M, (⟨i, hi⟩ : Fin M) ∈ loud) ∨
      (∃ hi1 : i + 1 < M, (⟨i + 1, hi1⟩ : Fin M) ∈ loud))) := by
      dsimp only [S]
      rw [Finset.range_add_one, Finset.filter_insert]
      have hpred : (∃ hi : k < M, (⟨k, hi⟩ : Fin M) ∈ loud) ∨
          (∃ hi1 : k + 1 < M, (⟨k + 1, hi1⟩ : Fin M) ∈ loud) := by
        rcases he with h | h
        · exact Or.inl ⟨by omega, h⟩
        · exact Or.inr ⟨hk1, h⟩
      simp [hpred]
    rw [hS_eq, Finset.card_insert_of_notMem (by simp)]; simp
  omega

/-- Bottom-up deterministic decoder reconstructing `r mod 2^{n_j}` from `(base, loud, mVec, eVec)`. -/
private def decodeState (L j_card : ℕ) (fl : List ℕ) (loud : Finset (Fin fl.length))
    (base : ℕ) (mVec : Fin (j_card + 1) → ℕ) (eVec : Fin (2 * j_card) → ℕ) :
    ℕ → ℕ × Option ℕ
  | 0 =>
      let idx := fl.length - 1
      if hi : idx < fl.length then
        if (⟨idx, hi⟩ : Fin fl.length) ∈ loud then (base, none)
        else
          let rk := botRank loud idx
          let mv := if hrk : rk < j_card + 1 then mVec ⟨rk, hrk⟩ else 0
          (base, some mv)
      else (base, none)
  | step + 1 =>
      let idx := fl.length - 1 - (step + 1)
      let prev := decodeState L j_card fl loud base mVec eVec step
      if hi : idx < fl.length then
        if h1 : idx + 1 < fl.length then
          let n_cur := L - fl[idx]
          let n_prev := L - fl[idx + 1]
          let isLoudCur := (⟨idx, hi⟩ : Fin fl.length) ∈ loud
          let isLoudPrev := (⟨idx + 1, h1⟩ : Fin fl.length) ∈ loud
          if !isLoudCur ∧ !isLoudPrev then
            let mv := prev.2.getD 0
            (liftQuiet n_cur n_prev mv prev.1, some mv)
          else
            let rkE := edgeRank loud idx
            let eb := if hrkE : rkE < 2 * j_card then eVec ⟨rkE, hrkE⟩ else 0
            let r_next := prev.1 + eb * 2 ^ n_prev
            if isLoudCur then (r_next, none)
            else
              let rkB := botRank loud idx
              let mv := if hrkB : rkB < j_card + 1 then mVec ⟨rkB, hrkB⟩ else 0
              (r_next, some mv)
        else prev
      else prev

/-- **Theorem 3B (`0` Axioms, Bottom-Up Unique-Lift Cardinality Bound):**
For every `L ≥ 8` and `K : ℕ`, with `M = (freeDepthList L).length`,
`(freeExceptionalSet L K).card ≤ 2^10 * ∑ j ≤ K, choose M j * 2^(6 * j) * choose (L + j + 1) (j + 1)`. -/
theorem bottom_up_unique_lift_card_bound {L K : ℕ} (hL : 8 ≤ L) :
    (freeExceptionalSet L K).card ≤
      2 ^ 10 * ∑ j ∈ Finset.range (K + 1),
        Nat.choose (freeDepthList L).length j * 2 ^ (6 * j) * Nat.choose (L + j + 1) (j + 1) := by
  set fl := freeDepthList L
  set M := fl.length
  have hM_pos : 0 < M := List.length_pos_of_ne_nil (freeDepthList_nonempty hL)
  have hfl_all : ∀ s ∈ fl, 2 ≤ s ∧ s + 6 ≤ L ∧ isFreeDepth s = true := fun s hs =>
    (mem_freeDepthList_iff (by omega)).mp hs
  have hhead : fl[0]'hM_pos = 2 := freeDepthList_head_eq_two hL
  have hlast := freeDepthList_last_bounds hL
  have hgap_lo : ∀ idx (h1 : idx + 1 < M), fl[idx]'(by omega) ≤ fl[idx + 1]'(h1) := by
    intro idx h1
    have hpw : fl.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
    exact le_of_lt ((List.pairwise_iff_getElem.mp hpw) idx (idx + 1) (by omega) h1 (by omega))
  have hgap_hi : ∀ idx (h1 : idx + 1 < M), fl[idx + 1]'(h1) ≤ fl[idx]'(by omega) + 3 :=
    freeDepthList_consecutive_gap_le_three L
  have hfl_from0 : flFrom L 0 = fl := by
    unfold flFrom; exact List.filter_eq_self.mpr fun _ _ => by simp
  -- Bound the Nat-level set before mapping into ZMod (2^L)
  set natSet := (Finset.range (2 ^ L)).filter (fun r => Odd r ∧ minLoudFree6 r 0 0 L ≤ K)
  have hcard_eq : (freeExceptionalSet L K).card ≤ natSet.card := Finset.card_image_le
  -- Partition natSet by exact witness loud count j ∈ Finset.range (K + 1)
  let sliceFn (j : ℕ) : Finset ℕ :=
    let L_sets := (Finset.univ : Finset (Fin M)).powersetCard j
    let bases := Finset.range 256
    let tops := Finset.range 4
    let mTuples := monoTuples (j + 1) L
    let eTuples := Fintype.piFinset (fun _ : Fin (2 * j) => Finset.range 8)
    L_sets.biUnion fun loud =>
      bases.biUnion fun base =>
        tops.biUnion fun top =>
          mTuples.biUnion fun mVec =>
            eTuples.image fun eVec =>
              (decodeState L j fl loud base mVec eVec (M - 1)).1 + top * 2 ^ (L - 2)
  have hcover : natSet ⊆ (Finset.range (K + 1)).biUnion sliceFn := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_lt, _, hml_le⟩
    have hr_lt' : r < 2 ^ L := Finset.mem_range.mp hr_lt
    rcases exists_freeDepth_witness_from L r hL L 0 0 (by omega) (by simp) with
      ⟨ms, hms_len0, hms_pw, hms_bds0, hms_diff0, hms_cnt0⟩
    have hms_len : ms.length = M := hms_len0.trans (congrArg List.length hfl_from0)
    have hfl_get : ∀ i (hi : i < ms.length),
        (flFrom L 0)[i]'(Nat.lt_of_lt_of_eq hi hms_len0) = fl[i]'(Nat.lt_of_lt_of_eq hi hms_len) :=
      fun i hi => by simp only [hfl_from0]
    have hms_bds : ∀ i (hi : i < ms.length),
        0 ≤ ms[i] ∧ ms[i] ≤ 0 + fl[i]'(Nat.lt_of_lt_of_eq hi hms_len) - 0 := fun i hi => by
      have h := hms_bds0 i hi; rwa [hfl_get i hi] at h
    have hms_diff : ∀ i (hi : i + 1 < ms.length),
        ms[i + 1] - ms[i] ≤
          fl[i + 1]'(Nat.lt_of_lt_of_eq hi hms_len) -
          fl[i]'(Nat.lt_of_lt_of_eq (Nat.lt_of_succ_lt hi) hms_len) :=
      fun i hi => by
        have h := hms_diff0 i hi
        rwa [hfl_get (i + 1) hi, hfl_get i (Nat.lt_of_succ_lt hi)] at h
    have hms_cnt : ((List.range ms.length).filter (fun i =>
        if hi : i < ms.length then
          decide (isQuiet6 (L - fl[i]'(Nat.lt_of_lt_of_eq hi hms_len)) ms[i] r = false)
        else false)).length ≤ minLoudFree6 r 0 0 L := by
      have hcongr : (List.range ms.length).filter (fun i =>
          if hi : i < ms.length then
            decide (isQuiet6 (L - fl[i]'(Nat.lt_of_lt_of_eq hi hms_len)) ms[i] r = false)
          else false) =
        (List.range ms.length).filter (fun i =>
          if hi : i < ms.length then
            decide (isQuiet6 (L - (flFrom L 0)[i]'(Nat.lt_of_lt_of_eq hi hms_len0)) ms[i] r = false)
          else false) := by
        refine List.filter_congr fun i _ => ?_
        split_ifs with hi
        · rw [hfl_get i hi]
        · rfl
      rw [hcongr]; exact hms_cnt0
    set loud : Finset (Fin M) := Finset.univ.filter fun i : Fin M =>
      isQuiet6 (L - fl[i.val]'i.isLt) (ms[i.val]'(by omega)) r = false
    have hloud_card : loud.card ≤ K := by
      have hcard_f : loud.card = ((List.range ms.length).filter (fun i =>
          if hi : i < ms.length then
            decide (isQuiet6 (L - fl[i]'(by omega)) ms[i] r = false)
          else false)).length := by
        have hnd : ((List.range ms.length).filter (fun i =>
            if hi : i < ms.length then
              decide (isQuiet6 (L - fl[i]'(by omega)) ms[i] r = false)
            else false)).Nodup :=
          List.Nodup.filter _ List.nodup_range
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_bij (fun (i : Fin M) _ => i.val) ?_ ?_ ?_
        · intro i hi
          have hq := (Finset.mem_filter.mp hi).2
          rw [List.mem_toFinset, List.mem_filter, List.mem_range]
          refine ⟨by omega, ?_⟩
          simp only [show i.val < ms.length by omega, ↓reduceDIte, decide_eq_true_eq]
          exact hq
        · intro a _ b _ hab; exact Fin.ext hab
        · intro v hv
          rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hv
          have hvM : v < M := by omega
          refine ⟨⟨v, hvM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          simpa only [hv.1, ↓reduceDIte, decide_eq_true_eq] using hv.2
      rw [hcard_f]; exact hms_cnt.trans hml_le
    set j : ℕ := loud.card
    -- Build canonical mVec (monotone) and eVec (bounded by 8)
    let botAt (rk : ℕ) : ℕ :=
      let s := (Finset.univ : Finset (Fin M)).filter (fun i =>
        i ∉ loud ∧ (i.val + 1 = M ∨ ∃ h1 : i.val + 1 < M, (⟨i.val + 1, h1⟩ : Fin M) ∈ loud) ∧
        botRank loud i.val = rk)
      if hne : s.Nonempty then ms[(s.min' hne).val]'(by omega) else L
    let mVec : Fin (j + 1) → ℕ := fun k =>
      let prevs := (Finset.range (k.val + 1)).filter (fun rk =>
        ((Finset.univ : Finset (Fin M)).filter (fun i =>
          i ∉ loud ∧ (i.val + 1 = M ∨ ∃ h1 : i.val + 1 < M, (⟨i.val + 1, h1⟩ : Fin M) ∈ loud) ∧
          botRank loud i.val = rk)).Nonempty)
      if hne : prevs.Nonempty then botAt (prevs.max' hne) else 0
    have hms_mono : ∀ a b : ℕ, (ha : a < ms.length) → (hb : b < ms.length) → a ≤ b →
        ms[a]'ha ≤ ms[b]'hb := fun a b ha hb hab => by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hms_pw) a b ha hb hlt
    have hms_le_L : ∀ i (hi : i < ms.length), ms[i]'hi ≤ L := fun i hi => by
      have h1 := (hms_bds i hi).2
      have h2 := (hfl_all (fl[i]'(by omega)) (List.getElem_mem _)).2.1
      omega
    have hbotRank_strict : ∀ a b : Fin M, a.val < b.val →
        (a ∉ loud ∧ (a.val + 1 = M ∨ ∃ h1 : a.val + 1 < M, (⟨a.val + 1, h1⟩ : Fin M) ∈ loud)) →
        botRank loud a.val < botRank loud b.val := by
      intro a b hab ha
      unfold botRank
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => by
        rcases Finset.mem_filter.mp hx with ⟨hx_r, hx_p⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hx_r; omega), hx_p⟩,
        fun he => ?_⟩
      have hmem : a.val ∈ (Finset.range b.val).filter (fun i =>
          if hi : i < M then
            (⟨i, hi⟩ : Fin M) ∉ loud ∧
            (i + 1 = M ∨ ∃ h1 : i + 1 < M, (⟨i + 1, h1⟩ : Fin M) ∈ loud)
          else False) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hab, by
          simp only [a.isLt, ↓reduceDIte]; exact ha⟩
      rw [← he, Finset.mem_filter] at hmem
      exact lt_irrefl _ (Finset.mem_range.mp hmem.1)
    have hmVec_at_bot : ∀ i : Fin M,
        i ∉ loud → (i.val + 1 = M ∨ ∃ h1 : i.val + 1 < M, (⟨i.val + 1, h1⟩ : Fin M) ∈ loud) →
        ∀ hlt : botRank loud i.val < j + 1,
          mVec ⟨botRank loud i.val, hlt⟩ = ms[i.val]'(by omega) := by
      intro i hi hcond hlt
      set rk := botRank loud i.val
      have hmem_s : i ∈ (Finset.univ : Finset (Fin M)).filter (fun x =>
          x ∉ loud ∧ (x.val + 1 = M ∨ ∃ h1 : x.val + 1 < M, (⟨x.val + 1, h1⟩ : Fin M) ∈ loud) ∧
          botRank loud x.val = rk) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hcond, rfl⟩
      have hne_p : ((Finset.range (rk + 1)).filter (fun q =>
          ((Finset.univ : Finset (Fin M)).filter (fun x =>
            x ∉ loud ∧ (x.val + 1 = M ∨ ∃ h1 : x.val + 1 < M, (⟨x.val + 1, h1⟩ : Fin M) ∈ loud) ∧
            botRank loud x.val = q)).Nonempty)).Nonempty :=
        ⟨rk, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨i, hmem_s⟩⟩⟩
      have hmax_eq : ((Finset.range (rk + 1)).filter _).max' hne_p = rk := by
        refine le_antisymm ?_ (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨i, hmem_s⟩⟩))
        have hm := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne_p)).1
        omega
      dsimp only [mVec]; rw [dite_eq_left hne_p, hmax_eq]
      dsimp only [botAt]
      have hne_s : ((Finset.univ : Finset (Fin M)).filter (fun x =>
          x ∉ loud ∧ (x.val + 1 = M ∨ ∃ h1 : x.val + 1 < M, (⟨x.val + 1, h1⟩ : Fin M) ∈ loud) ∧
          botRank loud x.val = rk)).Nonempty := ⟨i, hmem_s⟩
      rw [dite_eq_left hne_s]
      have heq_min : ((Finset.univ : Finset (Fin M)).filter (fun x =>
          x ∉ loud ∧ (x.val + 1 = M ∨ ∃ h1 : x.val + 1 < M, (⟨x.val + 1, h1⟩ : Fin M) ∈ loud) ∧
          botRank loud x.val = rk)).min' hne_s = i := by
        set x := ((Finset.univ : Finset (Fin M)).filter (fun x =>
          x ∉ loud ∧ (x.val + 1 = M ∨ ∃ h1 : x.val + 1 < M, (⟨x.val + 1, h1⟩ : Fin M) ∈ loud) ∧
          botRank loud x.val = rk)).min' hne_s
        have hx_m := (Finset.mem_filter.mp (Finset.min'_mem _ hne_s)).2
        have hxr : botRank loud x.val = rk := hx_m.2.2
        by_contra hne_x
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_x) with hlt_x | hgt_x
        · have := hbotRank_strict x i hlt_x ⟨hx_m.1, hx_m.2.1⟩; omega
        · have := hbotRank_strict i x hgt_x ⟨hi, hcond⟩; omega
      simp [heq_min]
    have hmVec_mem : mVec ∈ monoTuples (j + 1) L := by
      rw [monoTuples, Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · intro k
        rw [Finset.mem_range]
        dsimp only [mVec]
        split_ifs with hne
        · dsimp only [botAt]
          split_ifs with hne2
          · have hlt_m := hms_le_L _ (by omega : ((Finset.univ.filter _).min' hne2).val < ms.length)
            omega
          · omega
        · omega
      · intro a b hab
        dsimp only [mVec]
        split_ifs with ha hb hb
        · have hmax_le : ((Finset.range (a.val + 1)).filter _).max' ha ≤
              ((Finset.range (b.val + 1)).filter _).max' hb :=
            Finset.le_max' _ _ (by
              rcases Finset.mem_filter.mp (Finset.max'_mem _ ha) with ⟨hr, hne_x⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega), hne_x⟩)
          have hna := (Finset.mem_filter.mp (Finset.max'_mem _ ha)).2
          have hnb := (Finset.mem_filter.mp (Finset.max'_mem _ hb)).2
          dsimp only [botAt]; rw [dite_eq_left hna, dite_eq_left hnb]
          have hxa := (Finset.mem_filter.mp (Finset.min'_mem _ hna)).2
          have hxb := (Finset.mem_filter.mp (Finset.min'_mem _ hnb)).2
          have hval_le : (((Finset.univ : Finset (Fin M)).filter _).min' hna).val ≤
              (((Finset.univ : Finset (Fin M)).filter _).min' hnb).val := by
            by_contra hgt; push Not at hgt
            have := hbotRank_strict _ _ hgt ⟨hxb.1, hxb.2.1⟩; omega
          exact hms_mono _ _ (by omega) (by omega) hval_le
        · exfalso
          rcases Finset.mem_filter.mp (Finset.max'_mem _ ha) with ⟨hr, hne_x⟩
          exact hb ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega), hne_x⟩⟩
        · exact Nat.zero_le _
        · exact le_rfl
    let eAt (rk : ℕ) : ℕ :=
      let s := (Finset.univ : Finset (Fin (M - 1))).filter (fun k =>
        ((⟨k.val, by omega⟩ : Fin M) ∈ loud ∨ (⟨k.val + 1, by omega⟩ : Fin M) ∈ loud) ∧
        edgeRank loud k.val = rk)
      if hne : s.Nonempty then
        let k := (s.min' hne).val
        (r % 2 ^ (L - fl[k]'(by omega))) / 2 ^ (L - fl[k + 1]'(by omega))
      else 0
    let eVec : Fin (2 * j) → ℕ := fun k => eAt k.val
    have heVec_mem : eVec ∈ Fintype.piFinset (fun _ : Fin (2 * j) => Finset.range 8) := by
      rw [Fintype.mem_piFinset]
      intro rk; rw [Finset.mem_range]
      dsimp only [eVec, eAt]
      split_ifs with hne
      · set k := (Finset.min' _ hne).val
        have hgap := hgap_hi k (by have := (Finset.min' _ hne).isLt; omega)
        have hlo := hgap_lo k (by have := (Finset.min' _ hne).isLt; omega)
        have hL6 := (hfl_all (fl[k + 1]'(by have := (Finset.min' _ hne).isLt; omega))
          (List.getElem_mem _)).2.1
        have hsub_le : (L - fl[k]'(by have := (Finset.min' _ hne).isLt; omega)) -
            (L - fl[k + 1]'(by have := (Finset.min' _ hne).isLt; omega)) ≤ 3 := by omega
        have hnum_lt : r % 2 ^ (L - fl[k]'(by have := (Finset.min' _ hne).isLt; omega)) <
            8 * 2 ^ (L - fl[k + 1]'(by have := (Finset.min' _ hne).isLt; omega)) := by
          calc r % 2 ^ (L - fl[k]'(by have := (Finset.min' _ hne).isLt; omega))
              < 2 ^ (L - fl[k]'(by have := (Finset.min' _ hne).isLt; omega)) :=
                Nat.mod_lt _ (by positivity)
            _ = 2 ^ ((L - fl[k]'(by have := (Finset.min' _ hne).isLt; omega)) -
                  (L - fl[k + 1]'(by have := (Finset.min' _ hne).isLt; omega))) *
                2 ^ (L - fl[k + 1]'(by have := (Finset.min' _ hne).isLt; omega)) := by
                  rw [← pow_add]
                  congr 1
                  have := (Finset.min' _ hne).isLt
                  omega
            _ ≤ 8 * 2 ^ (L - fl[k + 1]'(by have := (Finset.min' _ hne).isLt; omega)) :=
                Nat.mul_le_mul_right _ (by
                  calc 2 ^ _ ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hsub_le
                    _ = 8 := by decide)
        exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hnum_lt (le_of_eq (mul_comm _ _)))
      · decide
    have hbase_lt : r % 2 ^ (L - fl[M - 1]'(by omega)) < 256 := by
      have hl1 : L - 8 ≤ fl[M - 1]'(by omega) := hlast.1
      have hsub : L - fl[M - 1]'(by omega) ≤ 8 := by omega
      calc r % 2 ^ (L - fl[M - 1]'(by omega))
          < 2 ^ (L - fl[M - 1]'(by omega)) := Nat.mod_lt _ (by positivity)
        _ ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hsub
        _ = 256 := by decide
    have htop_lt : r / 2 ^ (L - 2) < 4 := by
      refine Nat.div_lt_of_lt_mul ?_
      calc r < 2 ^ L := hr_lt'
        _ = 2 ^ (L - 2) * 4 := by
            conv_lhs => rw [show L = (L - 2) + 2 by omega, pow_add]; norm_num
    set base := r % 2 ^ (L - fl[M - 1]'(by omega))
    set top := r / 2 ^ (L - 2)
    have hedgeRank_strict : ∀ a b : Fin (M - 1), a.val < b.val →
        ((⟨a.val, by omega⟩ : Fin M) ∈ loud ∨ (⟨a.val + 1, by omega⟩ : Fin M) ∈ loud) →
        edgeRank loud a.val < edgeRank loud b.val := by
      intro a b hab ha
      unfold edgeRank
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => by
        rcases Finset.mem_filter.mp hx with ⟨hx_r, hx_p⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hx_r; omega), hx_p⟩,
        fun he => ?_⟩
      have hmem : a.val ∈ (Finset.range b.val).filter (fun i =>
          (∃ hi : i < M, (⟨i, hi⟩ : Fin M) ∈ loud) ∨
          (∃ hi1 : i + 1 < M, (⟨i + 1, hi1⟩ : Fin M) ∈ loud)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hab, by
          rcases ha with h | h
          · exact Or.inl ⟨by omega, h⟩
          · exact Or.inr ⟨by omega, h⟩⟩
      rw [← he, Finset.mem_filter] at hmem
      exact lt_irrefl _ (Finset.mem_range.mp hmem.1)
    have heVec_at : ∀ (k : ℕ) (hk1 : k + 1 < M),
        ((⟨k, by omega⟩ : Fin M) ∈ loud ∨ (⟨k + 1, hk1⟩ : Fin M) ∈ loud) →
        ∀ hrk : edgeRank loud k < 2 * j,
          eVec ⟨edgeRank loud k, hrk⟩ = (r % 2 ^ (L - fl[k]'(by omega))) / 2 ^ (L - fl[k + 1]'hk1) := by
      intro k hk1 he hrk
      have hmem : (⟨k, by omega⟩ : Fin (M - 1)) ∈ (Finset.univ : Finset (Fin (M - 1))).filter (fun x =>
          ((⟨x.val, by omega⟩ : Fin M) ∈ loud ∨ (⟨x.val + 1, by omega⟩ : Fin M) ∈ loud) ∧
          edgeRank loud x.val = edgeRank loud k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, rfl⟩
      have hne : ((Finset.univ : Finset (Fin (M - 1))).filter (fun x =>
          ((⟨x.val, by omega⟩ : Fin M) ∈ loud ∨ (⟨x.val + 1, by omega⟩ : Fin M) ∈ loud) ∧
          edgeRank loud x.val = edgeRank loud k)).Nonempty := ⟨⟨k, by omega⟩, hmem⟩
      dsimp only [eVec, eAt]; rw [dite_eq_left hne]
      have heq_min : (Finset.min' _ hne).val = k := by
        set x := Finset.min' _ hne
        have hx_m := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        have hxr : edgeRank loud x.val = edgeRank loud k := hx_m.2
        have hxm_lt : x.val < M - 1 := x.isLt
        by_contra hne_x
        rcases lt_or_gt_of_ne hne_x with hlt_x | hgt_x
        · have := hedgeRank_strict x ⟨k, by omega⟩ hlt_x hx_m.1
          dsimp only at this; omega
        · have := hedgeRank_strict ⟨k, by omega⟩ x hgt_x he
          dsimp only at this; omega
      simp [heq_min]
    -- Stronger exact quiet-run invariant proved cleanly below:
    have hinv_exact : ∀ step : ℕ, step ≤ M - 1 →
        let idx := M - 1 - step
        have hidx : idx < M := by omega
        let st := decodeState L j fl loud base mVec eVec step
        st.1 = r % 2 ^ (L - fl[idx]'hidx) ∧
        ((⟨idx, hidx⟩ : Fin M) ∉ loud →
          ∃ b_idx : ℕ, ∃ hb_lt : b_idx < M, idx ≤ b_idx ∧
            st.2 = some (ms[b_idx]'(hms_len ▸ hb_lt)) ∧
            isQuiet6 (L - fl[b_idx]'hb_lt) (ms[b_idx]'(hms_len ▸ hb_lt)) r = true ∧
            signedRes (L - fl[idx]'hidx) (ms[idx]'(hms_len ▸ hidx)) r =
              (3 : ℤ) ^ (ms[b_idx]'(hms_len ▸ hb_lt) - ms[idx]'(hms_len ▸ hidx)) *
              signedRes (L - fl[b_idx]'hb_lt) (ms[b_idx]'(hms_len ▸ hb_lt)) r) := by
      intro step
      induction step with
      | zero =>
          intro _
          simp only [decodeState, Nat.sub_zero]
          have hhi : M - 1 < M := by omega
          rw [dite_eq_left hhi]
          constructor
          · split_ifs <;> rfl
          · intro hnl
            rw [ite_eq_right hnl]
            have hrb := botRank_lt loud hhi ⟨hnl, Or.inl (by omega)⟩
            have hm_eq := hmVec_at_bot ⟨M - 1, hhi⟩ hnl (Or.inl (by dsimp only; omega)) hrb
            rw [dite_eq_left hrb]
            dsimp only at hm_eq
            rw [hm_eq]
            have hq : isQuiet6 (L - fl[M - 1]'hhi) (ms[M - 1]'(by omega)) r = true := by
              by_contra hnq
              have hqf : isQuiet6 (L - fl[M - 1]'hhi) (ms[M - 1]'(by omega)) r = false :=
                Bool.eq_false_iff.mpr hnq
              exact hnl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqf⟩)
            exact ⟨M - 1, hhi, le_rfl, rfl, hq, by simp⟩
      | succ step ih =>
          intro hstep
          have hhi : M - 1 - (step + 1) < M := by omega
          have h1 : M - 1 - (step + 1) + 1 < M := by omega
          have heq_prev : M - 1 - (step + 1) + 1 = M - 1 - step := by omega
          have hih := ih (by omega)
          set idx := M - 1 - (step + 1)
          set prev := decodeState L j fl loud base mVec eVec step
          have hprev_r : prev.1 = r % 2 ^ (L - fl[idx + 1]'h1) := by
            simpa only [heq_prev] using hih.1
          have hidx_def : fl.length - 1 - (step + 1) = idx := rfl
          have hstep_eq : decodeState L j fl loud base mVec eVec (step + 1) =
              if (!decide ((⟨idx, hhi⟩ : Fin M) ∈ loud)) = true ∧
                  (!decide ((⟨idx + 1, h1⟩ : Fin M) ∈ loud)) = true then
                (liftQuiet (L - fl[idx]'hhi) (L - fl[idx + 1]'h1) (prev.2.getD 0) prev.1, some (prev.2.getD 0))
              else
                (prev.1 + (if hrk : edgeRank loud idx < 2 * j then eVec ⟨edgeRank loud idx, hrk⟩ else 0) *
                    2 ^ (L - fl[idx + 1]'h1),
                  if (⟨idx, hhi⟩ : Fin M) ∈ loud then none
                  else some (if hrk : botRank loud idx < j + 1 then mVec ⟨botRank loud idx, hrk⟩ else 0)) := by
            conv_lhs => rw [decodeState]
            simp only [hidx_def]
            rw [dite_eq_left hhi, dite_eq_left h1]
            by_cases hlc : (⟨idx, hhi⟩ : Fin M) ∈ loud
            · simp [hlc, prev]
            · simp [hlc, prev]
          rw [show decodeState L j fl loud base mVec eVec (step + 1) = _ from hstep_eq]
          by_cases hb : (⟨idx, hhi⟩ : Fin M) ∉ loud ∧ (⟨idx + 1, h1⟩ : Fin M) ∉ loud
          · have hnl_c : (⟨idx, hhi⟩ : Fin M) ∉ loud := hb.1
            have hnl_p : (⟨idx + 1, h1⟩ : Fin M) ∉ loud := hb.2
            have hcond : (!decide ((⟨idx, hhi⟩ : Fin M) ∈ loud)) = true ∧
                (!decide ((⟨idx + 1, h1⟩ : Fin M) ∈ loud)) = true := by
              simp [hnl_c, hnl_p]
            have hih_p := hih.2 (by simpa only [heq_prev] using hnl_p)
            rcases hih_p with ⟨b_idx, hb_lt, hidx1_le0, hprev_m, hq_b, hforce_p0⟩
            have hidx1_le : idx + 1 ≤ b_idx := by omega
            have hforce_p : signedRes (L - fl[idx + 1]'h1) (ms[idx + 1]'(by omega)) r =
                (3 : ℤ) ^ (ms[b_idx]'(by omega) - ms[idx + 1]'(by omega)) *
                signedRes (L - fl[b_idx]'hb_lt) (ms[b_idx]'(by omega)) r := by
              simpa only [heq_prev] using hforce_p0
            have hq_c : isQuiet6 (L - fl[idx]'hhi) (ms[idx]'(by omega)) r = true := by
              by_contra hnq; exact hnl_c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hnq⟩)
            have hq_p : isQuiet6 (L - fl[idx + 1]'h1) (ms[idx + 1]'(by omega)) r = true := by
              by_contra hnq; exact hnl_p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hnq⟩)
            have hm_cp : ms[idx]'(by omega) ≤ ms[idx + 1]'(by omega) :=
              hms_mono idx (idx + 1) (by omega) (by omega) (by omega)
            have hm_pb : ms[idx + 1]'(by omega) ≤ ms[b_idx]'(by omega) :=
              hms_mono (idx + 1) b_idx (by omega) (by omega) hidx1_le
            have hbr := h6_three_step_bridge_exact_integer_forcing
              (n₁ := L - fl[idx]'hhi) (n₂ := L - fl[idx + 1]'h1)
              (j₁ := ms[idx]'(by omega)) (j₂ := ms[idx + 1]'(by omega)) (r := r)
              (by have := (hfl_all _ (List.getElem_mem h1)).2.1; omega)
              (by have := hgap_lo idx h1; omega)
              (by have := hgap_hi idx h1; omega)
              hm_cp
              (by have := hms_diff idx (by omega); have := hgap_hi idx h1; omega)
              hq_c hq_p
            have hforce_cb : signedRes (L - fl[idx]'hhi) (ms[idx]'(by omega)) r =
                (3 : ℤ) ^ (ms[b_idx]'(by omega) - ms[idx]'(by omega)) *
                signedRes (L - fl[b_idx]'hb_lt) (ms[b_idx]'(by omega)) r := by
              rw [hbr.1, hforce_p, ← mul_assoc, ← pow_add,
                show (ms[idx + 1]'(by omega) - ms[idx]'(by omega)) +
                  (ms[b_idx]'(by omega) - ms[idx + 1]'(by omega)) =
                  ms[b_idx]'(by omega) - ms[idx]'(by omega) by omega]
            -- Prove signedRes at (n_prev, ms[b_idx]) equals b_bot directly!
            set n_prev := L - fl[idx + 1]'h1
            set n_cur := L - fl[idx]'hhi
            set b_bot := signedRes (L - fl[b_idx]'hb_lt) (ms[b_idx]'(by omega)) r
            have hfl_pb : fl[idx + 1]'h1 ≤ fl[b_idx]'hb_lt := by
              rcases eq_or_lt_of_le hidx1_le with he | hlt
              · simp [he]
              · exact le_of_lt ((List.pairwise_iff_getElem.mp
                  (List.Pairwise.filter _ List.pairwise_lt_range)) (idx + 1) b_idx h1 hb_lt hlt)
            have hn_bot_le_prev : L - fl[b_idx]'hb_lt ≤ n_prev := by dsimp only [n_prev]; omega
            have hn_prev_ge6 : 6 ≤ n_prev := by
              have := (hfl_all _ (List.getElem_mem h1)).2.1; dsimp only [n_prev]; omega
            have hsres_bot_eq : signedRes n_prev (ms[b_idx]'(by omega)) r = b_bot := by
              have hbot_lt : |b_bot| < (2 : ℤ) ^ (L - fl[b_idx]'hb_lt - 6) := by
                unfold isQuiet6 at hq_b; exact decide_eq_true_eq.mp hq_b
              have hbot_half : |b_bot| < (2 : ℤ) ^ (n_prev - 1) :=
                lt_of_lt_of_le hbot_lt (pow_le_pow_right₀ (by norm_num) (by omega))
              have hd_p : (2 : ℤ) ^ n_prev ∣ ((3 : ℤ) ^ (1 + ms[b_idx]'(by omega)) * b_bot - (r : ℤ)) := by
                have hrw : (3 : ℤ) ^ (1 + ms[b_idx]'(by omega)) * b_bot - (r : ℤ) =
                    (3 : ℤ) ^ (1 + ms[idx + 1]'(by omega)) *
                      signedRes n_prev (ms[idx + 1]'(by omega)) r - (r : ℤ) := by
                  rw [hforce_p, ← mul_assoc, ← pow_add,
                    show 1 + ms[idx + 1]'(by omega) + (ms[b_idx]'(by omega) - ms[idx + 1]'(by omega)) =
                      1 + ms[b_idx]'(by omega) by omega]
                rw [hrw]; exact two_pow_dvd_three_pow_mul_signedRes_sub n_prev (ms[idx + 1]'(by omega)) r
              have hd_s := two_pow_dvd_three_pow_mul_signedRes_sub n_prev (ms[b_idx]'(by omega)) r
              have hd_diff : (2 : ℤ) ^ n_prev ∣
                  ((3 : ℤ) ^ (1 + ms[b_idx]'(by omega)) *
                    (signedRes n_prev (ms[b_idx]'(by omega)) r - b_bot)) := by
                have heq : (3 : ℤ) ^ (1 + ms[b_idx]'(by omega)) *
                    (signedRes n_prev (ms[b_idx]'(by omega)) r - b_bot) =
                    ((3 : ℤ) ^ (1 + ms[b_idx]'(by omega)) * signedRes n_prev (ms[b_idx]'(by omega)) r - (r : ℤ)) -
                    ((3 : ℤ) ^ (1 + ms[b_idx]'(by omega)) * b_bot - (r : ℤ)) := by ring
                rw [heq]; exact dvd_sub hd_s hd_p
              have hcop : IsCoprime ((2 : ℤ) ^ n_prev) ((3 : ℤ) ^ (1 + ms[b_idx]'(by omega))) :=
                (show IsCoprime (2 : ℤ) (3 : ℤ) from ⟨-1, 1, by norm_num⟩).pow
              have hd_b := hcop.dvd_of_dvd_mul_left hd_diff
              have hsb_le : |signedRes n_prev (ms[b_idx]'(by omega)) r| ≤ (2 : ℤ) ^ (n_prev - 1) := by
                set u := nodeU n_prev (ms[b_idx]'(by omega)) r
                have hu_lt : (u : ℤ) < (2 : ℤ) ^ n_prev := by exact_mod_cast (ZMod.val_lt _ : u < 2 ^ n_prev)
                have h2n : (2 : ℤ) ^ n_prev = 2 * (2 : ℤ) ^ (n_prev - 1) := by
                  conv_lhs => rw [show n_prev = (n_prev - 1) + 1 by omega, pow_succ']
                unfold signedRes; dsimp only
                split_ifs with hle
                · rw [abs_of_nonneg (Int.natCast_nonneg u)]; linarith
                · rw [abs_of_neg (by linarith)]; linarith
              have habs_lt : |signedRes n_prev (ms[b_idx]'(by omega)) r - b_bot| < (2 : ℤ) ^ n_prev := by
                have h2n : (2 : ℤ) ^ n_prev = 2 * (2 : ℤ) ^ (n_prev - 1) := by
                  conv_lhs => rw [show n_prev = (n_prev - 1) + 1 by omega, pow_succ']
                have htri := abs_sub (signedRes n_prev (ms[b_idx]'(by omega)) r) b_bot
                linarith
              by_contra hne
              have hd_abs : (2 : ℤ) ^ n_prev ∣ |signedRes n_prev (ms[b_idx]'(by omega)) r - b_bot| := by
                rcases hd_b with ⟨q, hq⟩
                rw [hq, abs_mul, abs_of_nonneg (by positivity)]; exact dvd_mul_right _ _
              have := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne)) hd_abs
              linarith
            have hlift_eq : liftQuiet n_cur n_prev (ms[b_idx]'(by omega)) (r % 2 ^ n_prev) = r % 2 ^ n_cur := by
              unfold liftQuiet
              rw [signedRes_congr_mod, hsres_bot_eq]
              have hd_c : (2 : ℤ) ^ n_cur ∣ ((3 : ℤ) ^ (1 + ms[b_idx]'(by omega)) * b_bot - (r : ℤ)) := by
                have hrw : (3 : ℤ) ^ (1 + ms[b_idx]'(by omega)) * b_bot - (r : ℤ) =
                    (3 : ℤ) ^ (1 + ms[idx]'(by omega)) *
                      signedRes n_cur (ms[idx]'(by omega)) r - (r : ℤ) := by
                  rw [hforce_cb, ← mul_assoc, ← pow_add,
                    show 1 + ms[idx]'(by omega) + (ms[b_idx]'(by omega) - ms[idx]'(by omega)) =
                      1 + ms[b_idx]'(by omega) by omega]
                rw [hrw]; exact two_pow_dvd_three_pow_mul_signedRes_sub n_cur (ms[idx]'(by omega)) r
              rcases hd_c with ⟨q, hq⟩
              have hre : (3 : ℤ) ^ (1 + ms[b_idx]'(by omega)) * b_bot = (r : ℤ) + (2 : ℤ) ^ n_cur * q := by linarith
              rw [hre, Int.add_mul_emod_self_left]
              have hm : (r : ℤ) % (2 : ℤ) ^ n_cur = ((r % 2 ^ n_cur : ℕ) : ℤ) := by
                exact_mod_cast (Int.natCast_mod r (2 ^ n_cur)).symm
              rw [hm]; exact Int.toNat_natCast (r % 2 ^ n_cur)
            rw [ite_eq_left hcond]
            constructor
            · dsimp only; rw [hprev_r, hprev_m, Option.getD_some, hlift_eq]
            · intro _; dsimp only; rw [hprev_m, Option.getD_some]
              exact ⟨b_idx, hb_lt, by omega, rfl, hq_b, hforce_cb⟩
          · have he_unforced : (⟨idx, hhi⟩ : Fin M) ∈ loud ∨ (⟨idx + 1, h1⟩ : Fin M) ∈ loud := by
              by_contra hno; push Not at hno; exact hb hno
            have hrkE := edgeRank_lt loud h1 he_unforced
            have hr_eq : prev.1 + eVec ⟨edgeRank loud idx, hrkE⟩ * 2 ^ (L - fl[idx + 1]'h1) =
                r % 2 ^ (L - fl[idx]'hhi) := by
              rw [hprev_r, heVec_at idx h1 he_unforced hrkE]
              have hlo := hgap_lo idx h1
              have hdvd : 2 ^ (L - fl[idx + 1]'h1) ∣ 2 ^ (L - fl[idx]'hhi) :=
                pow_dvd_pow 2 (by omega)
              have hmod_mod : r % 2 ^ (L - fl[idx + 1]'h1) =
                  (r % 2 ^ (L - fl[idx]'hhi)) % 2 ^ (L - fl[idx + 1]'h1) :=
                (Nat.mod_mod_of_dvd r hdvd).symm
              rw [hmod_mod, mul_comm _ (2 ^ _)]
              exact Nat.mod_add_div _ _
            have hcond_f : ¬ ((!decide ((⟨idx, hhi⟩ : Fin M) ∈ loud)) = true ∧
                (!decide ((⟨idx + 1, h1⟩ : Fin M) ∈ loud)) = true) := by
              intro ht
              simp only [Bool.not_eq_true', decide_eq_false_iff_not] at ht
              exact hb ht
            rw [ite_eq_right hcond_f]
            constructor
            · dsimp only; rw [dite_eq_left hrkE]; exact hr_eq
            · intro hnl_c
              have hlp : (⟨idx + 1, h1⟩ : Fin M) ∈ loud := he_unforced.resolve_left hnl_c
              have hrkB := botRank_lt loud hhi ⟨hnl_c, Or.inr ⟨h1, hlp⟩⟩
              have hq_c : isQuiet6 (L - fl[idx]'hhi) (ms[idx]'(by omega)) r = true := by
                by_contra hnq; exact hnl_c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hnq⟩)
              have hm_eq := hmVec_at_bot ⟨idx, hhi⟩ hnl_c (Or.inr ⟨h1, hlp⟩) hrkB
              dsimp only at hm_eq
              dsimp only; rw [ite_eq_right hnl_c, dite_eq_left hrkB, hm_eq]
              exact ⟨idx, hhi, le_rfl, rfl, hq_c, by rw [Nat.sub_self, pow_zero, one_mul]⟩
    have hr_recon : (decodeState L j fl loud base mVec eVec (M - 1)).1 + top * 2 ^ (L - 2) = r := by
      have h0 := (hinv_exact (M - 1) le_rfl).1
      have hfl0 : fl[M - 1 - (M - 1)]'(by omega) = 2 := by
        simpa only [Nat.sub_self] using hhead
      rw [hfl0] at h0
      rw [h0]; have := Nat.mod_add_div r (2 ^ (L - 2))
      have hm := mul_comm (2 ^ (L - 2)) (r / 2 ^ (L - 2))
      dsimp only [top]; omega
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [sliceFn, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Finset.mem_range]
    exact ⟨loud, rfl, base, hbase_lt, top, htop_lt, mVec, hmVec_mem, eVec, heVec_mem, hr_recon⟩
  -- Sum cardinalities over sliceFn
  calc (freeExceptionalSet L K).card
      ≤ natSet.card := hcard_eq
    _ ≤ ((Finset.range (K + 1)).biUnion sliceFn).card := Finset.card_le_card hcover
    _ ≤ ∑ j ∈ Finset.range (K + 1), (sliceFn j).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range (K + 1),
          2 ^ 10 * (Nat.choose M j * 2 ^ (6 * j) * Nat.choose (L + j + 1) (j + 1)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc (sliceFn j).card
            ≤ ∑ loud ∈ (Finset.univ : Finset (Fin M)).powersetCard j,
                ∑ base ∈ Finset.range 256,
                  ∑ top ∈ Finset.range 4,
                    ∑ mVec ∈ monoTuples (j + 1) L,
                      ((Fintype.piFinset (fun _ : Fin (2 * j) => Finset.range 8)).image _).card := by
                refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => ?_)
                refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => ?_)
                refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => ?_)
                exact Finset.card_biUnion_le
          _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin M)).powersetCard j,
                256 * (4 * (Nat.choose (L + j + 1) (j + 1) * 8 ^ (2 * j))) := by
                refine Finset.sum_le_sum fun loud _ => ?_
                have hinner : ∀ (base top : ℕ),
                    ∑ mVec ∈ monoTuples (j + 1) L,
                      ((Fintype.piFinset (fun _ : Fin (2 * j) => Finset.range 8)).image
                        (fun eVec => (decodeState L j fl loud base mVec eVec (M - 1)).1 +
                          top * 2 ^ (L - 2))).card ≤
                    Nat.choose (L + j + 1) (j + 1) * 8 ^ (2 * j) := fun base top => by
                  calc _ ≤ ∑ _ ∈ monoTuples (j + 1) L,
                          (Fintype.piFinset (fun _ : Fin (2 * j) => Finset.range 8)).card :=
                        Finset.sum_le_sum fun _ _ => Finset.card_image_le
                    _ = (monoTuples (j + 1) L).card * 8 ^ (2 * j) := by
                        rw [Finset.sum_const, smul_eq_mul, Fintype.card_piFinset]; simp
                    _ ≤ Nat.choose (L + j + 1) (j + 1) * 8 ^ (2 * j) :=
                        Nat.mul_le_mul_right _ (by
                          simpa [show L + (j + 1) = L + j + 1 by omega] using card_monoTuples_le (j + 1) L)
                calc _ ≤ ∑ _ ∈ Finset.range 256, ∑ _ ∈ Finset.range 4,
                        Nat.choose (L + j + 1) (j + 1) * 8 ^ (2 * j) :=
                      Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun t _ => hinner b t
                  _ = 256 * (4 * (Nat.choose (L + j + 1) (j + 1) * 8 ^ (2 * j))) := by
                      simp [Finset.sum_const, smul_eq_mul]
          _ = Nat.choose M j * (256 * (4 * (Nat.choose (L + j + 1) (j + 1) * 8 ^ (2 * j)))) := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
                Fintype.card_fin]
          _ = 2 ^ 10 * (Nat.choose M j * 2 ^ (6 * j) * Nat.choose (L + j + 1) (j + 1)) := by
              have h8 : 8 ^ (2 * j) = 2 ^ (6 * j) := by
                rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul, show 3 * (2 * j) = 6 * j by ring]
              rw [h8]; ring
    _ = 2 ^ 10 * ∑ j ∈ Finset.range (K + 1),
          Nat.choose M j * 2 ^ (6 * j) * Nat.choose (L + j + 1) (j + 1) := by
        rw [Finset.mul_sum]

end

end CollatzAnalytic.FreeDepthUniqueLiftCardBase

/- APAF Bioinformatics | FreeDepthUniqueLiftCardBase.lean | Approved | 2026-12-20 -/
