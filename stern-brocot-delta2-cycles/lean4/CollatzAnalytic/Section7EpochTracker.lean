/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.Section7TriangleGeometry
import CollatzAnalytic.Section7WhiteContraction
import CollatzAnalytic.Section7RenewalStopEquivB
import CollatzAnalytic.Section7Lemma79Vertical
import CollatzAnalytic.Section7EpochSetup

/-!
# `CollatzAnalytic.Section7EpochTracker`
-/

namespace CollatzAnalytic

open scoped BigOperators
open MeasureTheory Filter Topology CollatzLean
noncomputable section
open Classical

theorem epoch_width_step_bound {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ}
    (h2 : ∀ c ∈ cs, 2 ≤ c) {z : ℕ} (hz : z < epochCount n t_s L₀ ξ cs) :
    epochEndStep n t_s L₀ ξ cs z - epochStartStep n t_s L₀ ξ cs z ≤ epochWidth n t_s L₀ ξ cs z + 1 := by
  have heb := epochEndStep_bounds hz
  set s := epochStartStep n t_s L₀ ξ cs z
  set e := epochEndStep n t_s L₀ ξ cs z
  set w := epochWall n t_s L₀ ξ cs z
  set d := epochWidth n t_s L₀ ξ cs z
  have he1_le : s ≤ e - 1 := by omega
  have he1_lt : e - 1 < e := by omega
  have hsum_drop : ∀ i j, i ≤ j → j ≤ cs.length → 2 * (j - i) ≤ (cs.take j).sum - (cs.take i).sum := by
    intro i j hij hj
    have htake : cs.take j = cs.take i ++ ((cs.take j).drop i) := by
      have h := (List.take_append_drop i (cs.take j)).symm
      rwa [List.take_take, Nat.min_eq_left hij] at h
    have hs := congrArg List.sum htake
    rw [List.sum_append] at hs
    have hdrop_len : ((cs.take j).drop i).length = j - i := by
      simp [List.length_drop, List.length_take, Nat.min_eq_left hj]
    have hge2 : ∀ l : List ℕ, (∀ c ∈ l, 2 ≤ c) → 2 * l.length ≤ l.sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        have ha := hl a (by simp)
        have hl' := ih fun y hy => hl y (by simp [hy])
        simp; omega
    have hsub := hge2 ((cs.take j).drop i) fun c hc => h2 c (List.mem_of_mem_take (List.mem_of_mem_drop hc))
    omega
  have hs1 := hsum_drop s (e - 1) he1_le (by omega)
  by_cases he1_eq : e - 1 = s
  · omega
  · have hs_lt_e1 : s < e - 1 := by omega
    have hw_e1 := heb.2.2.1 (e - 1) hs_lt_e1 he1_lt
    have hw_eq : w = L₀ + 2 + (cs.take s).sum + d := rfl
    omega

theorem whiteCount_idx_ge {n t L : ℕ} {ξ : ZMod (3 ^ n)} (cs : List ℕ)
    (W : Finset ℕ) (hW : ∀ i ∈ W, i < cs.length ∧ isWhite n (n - (t + 2 * i)) (L + 2 + (cs.take i).sum) ξ) :
    W.card ≤ whiteCount n t L ξ cs := by
  induction cs generalizing t L W with
  | nil =>
    have h0 : W = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
      have := (hW i hi).1; simp at this
    subst h0; simp [whiteCount]
  | cons c cs ih =>
    let W' : Finset ℕ := (W.filter (0 < ·)).image (· - 1)
    have hW'_spec : ∀ j ∈ W', j < cs.length ∧
        isWhite n (n - (t + 2 + 2 * j)) (L + c + 2 + (cs.take j).sum) ξ := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
      rcases Finset.mem_filter.mp hi with ⟨hiW, hi0⟩
      have hsp := hW i hiW
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      refine ⟨by simpa using hsp.1, ?_⟩
      have htw := hsp.2
      rw [show t + 2 * (j + 1) = t + 2 + 2 * j by omega,
        List.take_succ_cons, List.sum_cons,
        show L + 2 + (c + (cs.take j).sum) = L + c + 2 + (cs.take j).sum by omega] at htw
      exact htw
    have ih' := ih (t := t + 2) (L := L + c) W' hW'_spec
    have hcard_split : W.card ≤ (if 0 ∈ W then 1 else 0) + W'.card := by
      have himg : (W'.image (· + 1)).card ≤ W'.card := Finset.card_image_le
      by_cases h0 : 0 ∈ W
      · have hsub : W ⊆ insert 0 (W'.image (· + 1)) := fun i hi => by
          cases i with
          | zero => simp
          | succ j =>
            refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_image.mpr
              ⟨j + 1, Finset.mem_filter.mpr ⟨hi, Nat.zero_lt_succ j⟩, rfl⟩, rfl⟩)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le 0 (W'.image (· + 1)))
        simp only [h0, ↓reduceIte]; omega
      · have hsub2 : W ⊆ W'.image (· + 1) := fun i hi => by
          cases i with
          | zero => exact absurd hi h0
          | succ j =>
            exact Finset.mem_image.mpr ⟨j, Finset.mem_image.mpr
              ⟨j + 1, Finset.mem_filter.mpr ⟨hi, Nat.zero_lt_succ j⟩, rfl⟩, rfl⟩
        have h1 := Finset.card_le_card hsub2
        simp only [h0, ↓reduceIte, zero_add]; omega
    exact le_trans hcard_split (by
      by_cases h0 : 0 ∈ W
      · have h0_white : isWhite n (n - t) (L + 2) ξ := by
          have := (hW 0 h0).2; simpa using this
        simp only [h0, ↓reduceIte, whiteCount, h0_white]; omega
      · simp only [h0, ↓reduceIte, zero_add, whiteCount]
        split_ifs <;> omega)

private theorem triangleExitCount_idx_ge {n t L : ℕ} {ξ : ZMod (3 ^ n)} (cs : List ℕ)
    (T : Finset ℕ) (hT : ∀ i ∈ T, ∃ h : i + 1 < cs.length,
      isBlack n (n - (t + 2 * i)) (L + 2 + (cs.take i).sum) ξ ∧
        pointVal2 n (n - (t + 2 * i)) (L + 2 + (cs.take i).sum) ξ < cs[i]) :
    T.card ≤ triangleExitCount n t L ξ cs := by
  induction cs generalizing t L T with
  | nil =>
    have h0 : T = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
      rcases hT i hi with ⟨h, _⟩; simp at h
    subst h0; simp [triangleExitCount]
  | cons c cs ih =>
    cases cs with
    | nil =>
      have h0 : T = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
        rcases hT i hi with ⟨h, _⟩; simp at h
      subst h0; simp [triangleExitCount]
    | cons c₂ rest =>
      let T' : Finset ℕ := (T.filter (0 < ·)).image (· - 1)
      have hT'_spec : ∀ j ∈ T', ∃ h : j + 1 < (c₂ :: rest).length,
          isBlack n (n - (t + 2 + 2 * j)) (L + c + 2 + ((c₂ :: rest).take j).sum) ξ ∧
            pointVal2 n (n - (t + 2 + 2 * j)) (L + c + 2 + ((c₂ :: rest).take j).sum) ξ <
              (c₂ :: rest)[j] := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
        rcases Finset.mem_filter.mp hi with ⟨hiT, hi0⟩
        rcases hT i hiT with ⟨hi_len, hblk, hpv⟩
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        refine ⟨by simpa using hi_len, ?_⟩
        rw [show t + 2 * (j + 1) = t + 2 + 2 * j by omega,
          List.take_succ_cons, List.sum_cons,
          show L + 2 + (c + ((c₂ :: rest).take j).sum) = L + c + 2 + ((c₂ :: rest).take j).sum by omega] at hblk hpv
        exact ⟨hblk, hpv⟩
      have ih' := ih (t := t + 2) (L := L + c) T' hT'_spec
      have htec : triangleExitCount n t L ξ (c :: c₂ :: rest) =
          (if isBlack n (n - t) (L + 2) ξ ∧ pointVal2 n (n - t) (L + 2) ξ < c then 1 else 0) +
            triangleExitCount n (t + 2) (L + c) ξ (c₂ :: rest) := rfl
      by_cases h0 : 0 ∈ T
      · rcases hT 0 h0 with ⟨_, hblk0, hpv0⟩
        have h0' : isBlack n (n - t) (L + 2) ξ ∧ pointVal2 n (n - t) (L + 2) ξ < c := by
          simpa using ⟨hblk0, hpv0⟩
        have hsub : T ⊆ insert 0 (T'.image (· + 1)) := fun i hi => by
          cases i with
          | zero => simp
          | succ j =>
            refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_image.mpr
              ⟨j + 1, Finset.mem_filter.mpr ⟨hi, Nat.zero_lt_succ j⟩, rfl⟩, rfl⟩)
        have hc1 : T.card ≤ 1 + (T'.image (· + 1)).card :=
          (Finset.card_le_card hsub).trans (by have := Finset.card_insert_le 0 (T'.image (· + 1)); omega)
        have hc2 : (T'.image (· + 1)).card ≤ T'.card := Finset.card_image_le
        simp only [htec, h0'.1, h0'.2, and_self, ↓reduceIte]; omega
      · have hsub : T ⊆ T'.image (· + 1) := fun i hi => by
          cases i with
          | zero => exact absurd hi h0
          | succ j =>
            exact Finset.mem_image.mpr ⟨j, Finset.mem_image.mpr
              ⟨j + 1, Finset.mem_filter.mpr ⟨hi, Nat.zero_lt_succ j⟩, rfl⟩, rfl⟩
        have hc1 : T.card ≤ T'.card := (Finset.card_le_card hsub).trans Finset.card_image_le
        rw [htec]
        split_ifs <;> omega

theorem epochCount_le_one_add_white_add_tri {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)}
    (hξ : ¬ 3 ∣ ξ.val) (cs : List ℕ) (htm : t_s + 2 * cs.length + 15 ≤ n) :
    epochCount n t_s L₀ ξ cs ≤ 1 + whiteCount n t_s L₀ ξ cs + triangleExitCount n t_s L₀ ξ cs := by
  set ec := epochCount n t_s L₀ ξ cs
  rcases le_or_gt ec 1 with hec1 | hec_gt1
  · omega
  · have h_choice : ∀ z < ec - 1,
        (∃ i, epochStartStep n t_s L₀ ξ cs z ≤ i ∧ i < epochEndStep n t_s L₀ ξ cs z ∧
          isWhite n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ) ∨
        (let e := epochEndStep n t_s L₀ ξ cs z
         ∃ h : (e - 1) + 1 < cs.length,
           isBlack n (n - (t_s + 2 * (e - 1))) (L₀ + 2 + (cs.take (e - 1)).sum) ξ ∧
             pointVal2 n (n - (t_s + 2 * (e - 1))) (L₀ + 2 + (cs.take (e - 1)).sum) ξ < cs[e - 1]) := by
      intro z hz
      have hz_ec : z < ec := by omega
      have hsp := epochStartStep_spec hz_ec
      have heb := epochEndStep_bounds hz_ec
      have hord := epoch_order (show z < z + 1 by omega) (show z + 1 < ec by omega)
      have hsy_lt := (epochStartStep_spec (show z + 1 < ec by omega)).1
      set s := epochStartStep n t_s L₀ ξ cs z
      set e := epochEndStep n t_s L₀ ξ cs z
      set w := epochWall n t_s L₀ ξ cs z
      have he_lt_len : e < cs.length := by omega
      by_cases hexw : ∃ i, s ≤ i ∧ i < e ∧ isWhite n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ
      · exact Or.inl hexw
      · right
        have hall_blk : ∀ j, s ≤ j → j < e →
            isBlack n (n - (t_s + 2 * j)) (L₀ + 2 + (cs.take j).sum) ξ ∧
              pointWall n (n - (t_s + 2 * j)) (L₀ + 2 + (cs.take j).sum) ξ = w := by
          intro j hsj hje
          obtain ⟨d, rfl⟩ : ∃ d, j = s + d := ⟨j - s, by omega⟩
          induction d with
          | zero =>
            have hst := hsp.2; unfold isEpochStartAt at hst
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
            rw [Nat.add_zero]
            have hsteps : (runEpochTrk n t_s L₀ ξ (cs.take s)).steps = s :=
              (runEpochTrk_steps n t_s L₀ ξ (cs.take s)).trans (List.length_take_of_le hsp.1.le)
            have hcurL : (runEpochTrk n t_s L₀ ξ (cs.take s)).curL = L₀ + 2 + (cs.take s).sum :=
              runEpochTrk_curL n t_s L₀ ξ (cs.take s)
            have hb_s := hst.1.2
            rw [hsteps, hcurL] at hb_s
            exact ⟨hb_s, rfl⟩
          | succ d ih =>
            have ih' := ih (by omega) (by omega)
            have hnot_w : ¬ isWhite n (n - (t_s + 2 * (s + (d + 1)))) (L₀ + 2 + (cs.take (s + (d + 1))).sum) ξ :=
              fun hw => hexw ⟨s + (d + 1), by omega, hje, hw⟩
            have hk_le : n - (t_s + 2 * (s + d)) ≤ n := Nat.sub_le _ _
            have hk15 : 15 ≤ n - (t_s + 2 * (s + d)) := by omega
            have hk2_13 : 13 ≤ n - (t_s + 2 * (s + (d + 1))) := by omega
            have hblk_next : isBlack n (n - (t_s + 2 * (s + (d + 1)))) (L₀ + 2 + (cs.take (s + (d + 1))).sum) ξ :=
              (isBlack_or_isWhite hk2_13 (Nat.sub_le _ _) ξ).resolve_right hnot_w
            have hsd_lt : s + d < cs.length := by have := heb.2.1; omega
            have hs_take : cs.take (s + d + 1) = cs.take (s + d) ++ [cs[s + d]] :=
              List.take_succ_eq_append_getElem hsd_lt
            have hs_take' : cs.take (s + (d + 1)) = cs.take (s + d) ++ [cs[s + d]] := by
              simpa [Nat.add_assoc] using hs_take
            have hsum_next : L₀ + 2 + (cs.take (s + (d + 1))).sum =
                (L₀ + 2 + (cs.take (s + d)).sum) + cs[s + d] := by
              rw [hs_take', List.sum_append, List.sum_singleton]; omega
            have hw_next : L₀ + 2 + (cs.take (s + (d + 1))).sum ≤ w := heb.2.2.1 (s + (d + 1)) (by omega) hje
            have hc_le_pv : cs[s + d] ≤ pointVal2 n (n - (t_s + 2 * (s + d))) (L₀ + 2 + (cs.take (s + d)).sum) ξ := by
              have hpw : pointWall n (n - (t_s + 2 * (s + d))) (L₀ + 2 + (cs.take (s + d)).sum) ξ = w := ih'.2
              dsimp [pointWall] at hpw
              omega
            have hsame := symRep_same_wall_of_le_val2 hk15 hk_le hξ ih'.1 hc_le_pv
            refine ⟨hblk_next, ?_⟩
            rw [show n - (t_s + 2 * (s + (d + 1))) = n - (t_s + 2 * (s + d)) - 2 by omega, hsum_next]
            exact hsame.2.1.trans ih'.2
        have hb_e1 := hall_blk (e - 1) (by omega) (by omega)
        have he1_take : cs.take e = cs.take (e - 1) ++ [cs[e - 1]] := by
          have := List.take_succ_eq_append_getElem (i := e - 1) (l := cs) (by omega)
          simpa [show e - 1 + 1 = e by omega] using this
        have hlt_w := heb.2.2.2 he_lt_len
        rw [he1_take, List.sum_append, List.sum_singleton] at hlt_w
        have hpw_eq : pointWall n (n - (t_s + 2 * (e - 1))) (L₀ + 2 + (cs.take (e - 1)).sum) ξ = w := hb_e1.2
        dsimp [pointWall] at hpw_eq
        have hpv_lt : pointVal2 n (n - (t_s + 2 * (e - 1))) (L₀ + 2 + (cs.take (e - 1)).sum) ξ < cs[e - 1] := by
          omega
        exact ⟨by have := heb.1; omega, hb_e1.1, hpv_lt⟩
    let Z_w := (Finset.range (ec - 1)).filter fun z =>
      ∃ i, epochStartStep n t_s L₀ ξ cs z ≤ i ∧ i < epochEndStep n t_s L₀ ξ cs z ∧
        isWhite n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ
    let Z_t := (Finset.range (ec - 1)) \ Z_w
    have hsplit_card : ec - 1 ≤ Z_w.card + Z_t.card := by
      have hc := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset
        (fun z => ∃ i, epochStartStep n t_s L₀ ξ cs z ≤ i ∧ i < epochEndStep n t_s L₀ ξ cs z ∧
          isWhite n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ)
        (Finset.range (ec - 1)))
      dsimp only [Z_t, Z_w]
      rw [Finset.card_range] at hc
      omega
    let pickW : ℕ → ℕ := fun z =>
      if h : z ∈ Z_w then Classical.choose (Finset.mem_filter.mp h).2 else 0
    have hpickW_inj : ∀ z₁ ∈ Z_w, ∀ z₂ ∈ Z_w, pickW z₁ = pickW z₂ → z₁ = z₂ := by
      intro z₁ hz₁ z₂ hz₂ heq
      have h1 := Classical.choose_spec (Finset.mem_filter.mp hz₁).2
      have h2 := Classical.choose_spec (Finset.mem_filter.mp hz₂).2
      simp only [pickW, hz₁, hz₂, ↓reduceDIte] at heq
      rcases lt_trichotomy z₁ z₂ with hlt | rfl | hgt
      · have hz2 : z₂ < ec := by
          have hr := Finset.mem_range.mp (Finset.mem_filter.mp hz₂).1
          omega
        have := epoch_order hlt hz2
        omega
      · rfl
      · have hz1 : z₁ < ec := by
          have hr := Finset.mem_range.mp (Finset.mem_filter.mp hz₁).1
          omega
        have := epoch_order hgt hz1
        omega
    let W := Z_w.image pickW
    have hW_card : Z_w.card = W.card := (Finset.card_image_of_injOn hpickW_inj).symm
    have hW_le : W.card ≤ whiteCount n t_s L₀ ξ cs := by
      refine whiteCount_idx_ge cs W fun i hi => ?_
      rcases Finset.mem_image.mp hi with ⟨z, hz, rfl⟩
      have hsp := Classical.choose_spec (Finset.mem_filter.mp hz).2
      have hz_ec : z < ec := by have := (Finset.mem_range.mp (Finset.mem_filter.mp hz).1); omega
      have heb := epochEndStep_bounds hz_ec
      simp only [pickW, hz, ↓reduceDIte]
      exact ⟨by omega, hsp.2.2⟩
    let pickT : ℕ → ℕ := fun z => epochEndStep n t_s L₀ ξ cs z - 1
    have hpickT_inj : ∀ z₁ ∈ Z_t, ∀ z₂ ∈ Z_t, pickT z₁ = pickT z₂ → z₁ = z₂ := by
      intro z₁ hz₁ z₂ hz₂ heq
      have hz₁' : z₁ < ec - 1 := Finset.mem_range.mp (Finset.mem_sdiff.mp hz₁).1
      have hz₂' : z₂ < ec - 1 := Finset.mem_range.mp (Finset.mem_sdiff.mp hz₂).1
      have hb1 := epochEndStep_bounds (by omega : z₁ < ec)
      have hb2 := epochEndStep_bounds (by omega : z₂ < ec)
      rcases lt_trichotomy z₁ z₂ with hlt | rfl | hgt
      · have hord := epoch_order hlt (by omega : z₂ < ec)
        dsimp [pickT] at heq; omega
      · rfl
      · have hord := epoch_order hgt (by omega : z₁ < ec)
        dsimp [pickT] at heq; omega
    let T := Z_t.image pickT
    have hT_card : Z_t.card = T.card := (Finset.card_image_of_injOn hpickT_inj).symm
    have hT_le : T.card ≤ triangleExitCount n t_s L₀ ξ cs := by
      refine triangleExitCount_idx_ge cs T fun i hi => ?_
      rcases Finset.mem_image.mp hi with ⟨z, hz, rfl⟩
      have hz_sdiff := Finset.mem_sdiff.mp hz
      have hz' : z < ec - 1 := Finset.mem_range.mp hz_sdiff.1
      have hnz : z ∉ Z_w := hz_sdiff.2
      rcases h_choice z hz' with hex | htri
      · exact absurd (Finset.mem_filter.mpr ⟨hz_sdiff.1, hex⟩) hnz
      · exact htri
    omega

theorem epochStartStep_eq_of_isStart {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ}
    {z j : ℕ} (hj : j < cs.length) (hstart : isEpochStartAt n t_s L₀ ξ z (cs.take j) = true) :
    z < epochCount n t_s L₀ ξ cs ∧ epochStartStep n t_s L₀ ξ cs z = j := by
  have htake : cs.take (j + 1) = cs.take j ++ [cs[j]] := List.take_succ_eq_append_getElem hj
  have hst : isEpochStartAt n t_s L₀ ξ z (cs.take j) = true := hstart
  unfold isEpochStartAt at hst
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
  have hinc : (runEpochTrk n t_s L₀ ξ (cs.take (j + 1))).epCount = z + 1 := by
    rw [htake, runEpochTrk_append, List.foldl_cons, List.foldl_nil]
    dsimp [stepEpochTrk]
    have hent : (trkClear (runEpochTrk n t_s L₀ ξ (cs.take j)) &&
        decide (isBlack n (n - (t_s + 2 * (runEpochTrk n t_s L₀ ξ (cs.take j)).steps))
          (runEpochTrk n t_s L₀ ξ (cs.take j)).curL ξ)) = true := by simp [hst.1.1, hst.1.2]
    rw [if_pos hent, hst.2]
  have hmono := runEpochTrk_epCount_mono (n := n) (t_s := t_s) (L₀ := L₀) (ξ := ξ) (cs := cs) (show j + 1 ≤ cs.length by omega)
  have hz_ec : z < epochCount n t_s L₀ ξ cs := by
    change z < (runEpochTrk n t_s L₀ ξ cs).epCount
    rw [← List.take_length (l := cs)]
    omega
  refine ⟨hz_ec, ?_⟩
  have hsp := epochStartStep_spec hz_ec
  set s := epochStartStep n t_s L₀ ξ cs z
  rcases lt_trichotomy s j with hlt | rfl | hgt
  · have htake_j : cs.take j = cs.take s ++ (cs.take j).drop s := by
      have h := (List.take_append_drop s (cs.take j)).symm
      rwa [List.take_take, Nat.min_eq_left hlt.le] at h
    have hne : (cs.take j).drop s ≠ [] := by
      intro hemp; have hl := congrArg List.length hemp
      simp [List.length_drop, List.length_take] at hl; omega
    have hf := isEpochStartAt_unique n t_s L₀ ξ z (cs.take s) ((cs.take j).drop s) hsp.2 hne
    rw [← htake_j, hstart] at hf; cases hf
  · rfl
  · have htake_s : cs.take s = cs.take j ++ (cs.take s).drop j := by
      have h := (List.take_append_drop j (cs.take s)).symm
      rwa [List.take_take, Nat.min_eq_left hgt.le] at h
    have hne : (cs.take s).drop j ≠ [] := by
      intro hemp; have hl := congrArg List.length hemp
      simp [List.length_drop, List.length_take] at hl; omega
    have hf := isEpochStartAt_unique n t_s L₀ ξ z (cs.take j) ((cs.take s).drop j) hstart hne
    rw [← htake_s, hsp.2] at hf; cases hf

theorem runEpochTrk_not_clear_spec {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ}
    (k : ℕ) (hk : k ≤ cs.length) (hnclr : trkClear (runEpochTrk n t_s L₀ ξ (cs.take k)) = false) :
    0 < (runEpochTrk n t_s L₀ ξ (cs.take k)).epCount ∧
      let z := (runEpochTrk n t_s L₀ ξ (cs.take k)).epCount - 1
      z < epochCount n t_s L₀ ξ cs ∧
        (runEpochTrk n t_s L₀ ξ (cs.take k)).curWall = some (epochWall n t_s L₀ ξ cs z) ∧
        epochStartStep n t_s L₀ ξ cs z < k ∧
        k ≤ epochEndStep n t_s L₀ ξ cs z := by
  induction k with
  | zero => simp [runEpochTrk, initEpochTrk, trkClear] at hnclr
  | succ k ih =>
    have hk_lt : k < cs.length := by omega
    have htake : cs.take (k + 1) = cs.take k ++ [cs[k]] := List.take_succ_eq_append_getElem hk_lt
    set st := runEpochTrk n t_s L₀ ξ (cs.take k)
    rw [htake, runEpochTrk_append, List.foldl_cons, List.foldl_nil] at hnclr
    change trkClear (stepEpochTrk n t_s ξ st cs[k]) = false at hnclr
    have hst_steps : st.steps = k := (runEpochTrk_steps n t_s L₀ ξ (cs.take k)).trans (List.length_take_of_le (by omega))
    have hst_curL : st.curL = L₀ + 2 + (cs.take k).sum := runEpochTrk_curL n t_s L₀ ξ (cs.take k)
    by_cases hclr : trkClear st = true
    · by_cases hblk : isBlack n (n - (t_s + 2 * st.steps)) st.curL ξ
      · have hent : (trkClear st && decide (isBlack n (n - (t_s + 2 * st.steps)) st.curL ξ)) = true := by
          simp [hclr, hblk]
        have his : isEpochStartAt n t_s L₀ ξ st.epCount (cs.take k) = true := by
          unfold isEpochStartAt; simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨hclr, hblk⟩, rfl⟩
        rcases epochStartStep_eq_of_isStart hk_lt his with ⟨hz_ec, hsz_eq⟩
        have hstep_ep : (stepEpochTrk n t_s ξ st cs[k]).epCount = st.epCount + 1 := by
          dsimp [stepEpochTrk]; simp [hent]
        have hstep_wall : (stepEpochTrk n t_s ξ st cs[k]).curWall =
            some (pointWall n (n - (t_s + 2 * st.steps)) st.curL ξ) := by
          dsimp [stepEpochTrk]; simp only [hclr, hblk, decide_true, Bool.and_self, ↓reduceIte]
        have hw_eq : pointWall n (n - (t_s + 2 * st.steps)) st.curL ξ =
            epochWall n t_s L₀ ξ cs st.epCount := by
          dsimp [epochWall]; rw [hsz_eq, hst_steps, hst_curL]
        have hle_w : (stepEpochTrk n t_s ξ st cs[k]).curL ≤ epochWall n t_s L₀ ξ cs st.epCount := by
          dsimp [trkClear] at hnclr
          rw [hstep_wall, hw_eq] at hnclr
          simp only [decide_eq_false_iff_not, not_lt] at hnclr
          exact hnclr
        have hcurL_next : (stepEpochTrk n t_s ξ st cs[k]).curL = L₀ + 2 + (cs.take (k + 1)).sum := by
          rw [htake, List.sum_append, List.sum_singleton]
          dsimp [stepEpochTrk]; omega
        have heb := epochEndStep_bounds hz_ec
        have hk1_le_e : k + 1 ≤ epochEndStep n t_s L₀ ξ cs st.epCount := by
          by_contra hnot
          have he_eq_k : epochEndStep n t_s L₀ ξ cs st.epCount = k := by omega
          have hw_lt := heb.2.2.2 (by rw [he_eq_k]; exact hk_lt)
          rw [he_eq_k] at hw_lt
          have hmono_sum : (cs.take k).sum ≤ (cs.take (k + 1)).sum := by
            rw [htake, List.sum_append, List.sum_singleton]; omega
          omega
        rw [htake, runEpochTrk_append, List.foldl_cons, List.foldl_nil]
        change 0 < (stepEpochTrk n t_s ξ st cs[k]).epCount ∧ _
        rw [hstep_ep, Nat.add_sub_cancel]
        exact ⟨Nat.zero_lt_succ _, hz_ec, hstep_wall.trans (congrArg some hw_eq),
          by omega, hk1_le_e⟩
      · have hstep_wall : (stepEpochTrk n t_s ξ st cs[k]).curWall = none := by
          dsimp [stepEpochTrk]; simp [hclr, hblk]
        have : trkClear (stepEpochTrk n t_s ξ st cs[k]) = true := by
          dsimp [trkClear]; rw [hstep_wall]
        rw [this] at hnclr; cases hnclr
    · have hclr_f : trkClear st = false := Bool.eq_false_iff.mpr hclr
      rcases ih (by omega) hclr_f with ⟨hep0, hz_ec, hw_st, hs_lt, hk_le⟩
      have hstep_eq : (stepEpochTrk n t_s ξ st cs[k]).epCount = st.epCount ∧
          (stepEpochTrk n t_s ξ st cs[k]).curWall = st.curWall := by
        dsimp [stepEpochTrk]; simp [hclr_f]
      have heb := epochEndStep_bounds hz_ec
      have hcurL_next : (stepEpochTrk n t_s ξ st cs[k]).curL = L₀ + 2 + (cs.take (k + 1)).sum := by
        rw [htake, List.sum_append, List.sum_singleton]
        dsimp [stepEpochTrk]; omega
      have hle_w : L₀ + 2 + (cs.take (k + 1)).sum ≤ epochWall n t_s L₀ ξ cs (st.epCount - 1) := by
        dsimp [trkClear] at hnclr
        rw [hstep_eq.2, hw_st, hcurL_next] at hnclr
        simp only [decide_eq_false_iff_not, not_lt] at hnclr
        exact hnclr
      have hk1_le_e : k + 1 ≤ epochEndStep n t_s L₀ ξ cs (st.epCount - 1) := by
        by_contra hnot
        have he_eq_k : epochEndStep n t_s L₀ ξ cs (st.epCount - 1) = k := by omega
        have hw_lt := heb.2.2.2 (by rw [he_eq_k]; exact hk_lt)
        rw [he_eq_k] at hw_lt
        have hmono_sum : (cs.take k).sum ≤ (cs.take (k + 1)).sum := by
          rw [htake, List.sum_append, List.sum_singleton]; omega
        omega
      rw [htake, runEpochTrk_append, List.foldl_cons, List.foldl_nil]
      change 0 < (stepEpochTrk n t_s ξ st cs[k]).epCount ∧ _
      rw [hstep_eq.1, hstep_eq.2]
      exact ⟨hep0, hz_ec, hw_st, by omega, hk1_le_e⟩

theorem epoch_interval_covering {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ}
    (htm : t_s + 2 * cs.length + 15 ≤ n) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ cs.length) :
    b - a ≤ whiteCount n t_s L₀ ξ cs +
      ∑ z ∈ (Finset.range (epochCount n t_s L₀ ξ cs)).filter
          (fun z => a < epochEndStep n t_s L₀ ξ cs z ∧ epochStartStep n t_s L₀ ξ cs z < b),
        (epochEndStep n t_s L₀ ξ cs z - epochStartStep n t_s L₀ ξ cs z) := by
  let I := Finset.Ico a b
  let Iw := I.filter fun i => isWhite n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ
  let Ie := I \ Iw
  let Z := (Finset.range (epochCount n t_s L₀ ξ cs)).filter
    fun z => a < epochEndStep n t_s L₀ ξ cs z ∧ epochStartStep n t_s L₀ ξ cs z < b
  have hI_card : b - a = Iw.card + Ie.card := by
    have hc := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset
      (fun i => isWhite n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ) I)
    dsimp only [Ie, Iw]
    rw [Nat.card_Ico] at hc
    omega
  have hIw_le : Iw.card ≤ whiteCount n t_s L₀ ξ cs := by
    refine whiteCount_idx_ge cs Iw fun i hi => ?_
    rcases Finset.mem_filter.mp hi with ⟨hiI, hiw⟩
    have hib := Finset.mem_Ico.mp hiI
    exact ⟨by omega, hiw⟩
  have hie_sub : Ie ⊆ Z.biUnion (fun z => Finset.Ico (epochStartStep n t_s L₀ ξ cs z) (epochEndStep n t_s L₀ ξ cs z)) := by
    intro i hi
    rcases Finset.mem_sdiff.mp hi with ⟨hiI, hinw⟩
    have hib := Finset.mem_Ico.mp hiI
    have hi_len : i < cs.length := by omega
    have hinw' : ¬ isWhite n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ :=
      fun hw => hinw (Finset.mem_filter.mpr ⟨hiI, hw⟩)
    have hblk : isBlack n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ :=
      (isBlack_or_isWhite (by omega) (Nat.sub_le _ _) ξ).resolve_right hinw'
    set st := runEpochTrk n t_s L₀ ξ (cs.take i)
    have hsteps : st.steps = i := (runEpochTrk_steps n t_s L₀ ξ (cs.take i)).trans (List.length_take_of_le (by omega))
    have hcurL : st.curL = L₀ + 2 + (cs.take i).sum := runEpochTrk_curL n t_s L₀ ξ (cs.take i)
    by_cases hclr : trkClear st = true
    · have his : isEpochStartAt n t_s L₀ ξ st.epCount (cs.take i) = true := by
        unfold isEpochStartAt
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hclr, by rw [hsteps, hcurL]; exact hblk⟩, rfl⟩
      rcases epochStartStep_eq_of_isStart hi_len his with ⟨hz_ec, hsz_eq⟩
      have heb := epochEndStep_bounds hz_ec
      refine Finset.mem_biUnion.mpr ⟨st.epCount, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hz_ec, by omega, by omega⟩, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
    · have hclr_f : trkClear st = false := Bool.eq_false_iff.mpr hclr
      rcases runEpochTrk_not_clear_spec i (by omega) hclr_f with ⟨_, hz_ec, hwall, hs_lt, hi_le⟩
      set z := st.epCount - 1
      by_cases hi_eq_e : i = epochEndStep n t_s L₀ ξ cs z
      · have heb := epochEndStep_bounds hz_ec
        have hw_lt := heb.2.2.2 (by omega : epochEndStep n t_s L₀ ξ cs z < cs.length)
        rw [← hi_eq_e] at hw_lt
        exfalso
        dsimp [trkClear] at hclr_f
        rw [hwall, hcurL] at hclr_f
        simp [hw_lt] at hclr_f
      · refine Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hz_ec, by omega, by omega⟩, Finset.mem_Ico.mpr ⟨hs_lt.le, by omega⟩⟩
  have hIe_le : Ie.card ≤ ∑ z ∈ Z, (epochEndStep n t_s L₀ ξ cs z - epochStartStep n t_s L₀ ξ cs z) := by
    calc Ie.card ≤ (Z.biUnion fun z => Finset.Ico (epochStartStep n t_s L₀ ξ cs z)
            (epochEndStep n t_s L₀ ξ cs z)).card := Finset.card_le_card hie_sub
      _ ≤ ∑ z ∈ Z, (Finset.Ico (epochStartStep n t_s L₀ ξ cs z) (epochEndStep n t_s L₀ ξ cs z)).card :=
          Finset.card_biUnion_le
      _ = ∑ z ∈ Z, (epochEndStep n t_s L₀ ξ cs z - epochStartStep n t_s L₀ ξ cs z) := by
          refine Finset.sum_congr rfl fun z _ => Nat.card_Ico ..
  dsimp only [Z] at hIe_le
  omega

theorem sum_take_sub_eq_sum_ico (cs : List ℕ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ cs.length) :
    (cs.take a).sum ≤ (cs.take b).sum ∧
      (cs.take b).sum - (cs.take a).sum = ∑ i ∈ Finset.Ico a b, cs[i]! := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have ih' := ih (by omega) (by omega)
    have hlt : a + d < cs.length := by omega
    have htake : cs.take (a + d + 1) = cs.take (a + d) ++ [cs[a + d]] :=
      List.take_succ_eq_append_getElem hlt
    have hs1 : (cs.take (a + d)).sum ≤ (cs.take (a + d + 1)).sum := by
      rw [htake, List.sum_append, List.sum_singleton]; omega
    rw [show a + (d + 1) = a + d + 1 by omega]
    refine ⟨le_trans ih'.1 hs1, ?_⟩
    rw [htake, List.sum_append, List.sum_singleton, Finset.sum_Ico_succ_top (by omega)]
    rw [getElem!_pos cs (a + d) hlt]
    omega

theorem finset_sum_biUnion_le_nat {α β : Type*} [DecidableEq α] (S : Finset β)
    (F : β → Finset α) (g : α → ℕ) :
    ∑ x ∈ S.biUnion F, g x ≤ ∑ b ∈ S, ∑ x ∈ F b, g x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hb]
    have hunion : ∑ x ∈ F b ∪ s.biUnion F, g x ≤ ∑ x ∈ F b, g x + ∑ x ∈ s.biUnion F, g x := by
      have hss := Finset.sum_sdiff (Finset.subset_union_left (s₁ := F b) (s₂ := s.biUnion F)) (f := g)
      have hsub1 : (F b ∪ s.biUnion F) \ F b ⊆ s.biUnion F := by
        intro x hx; rcases Finset.mem_sdiff.mp hx with ⟨hu, hnf⟩
        rcases Finset.mem_union.mp hu with hfb | hs; exact absurd hfb hnf; exact hs
      have hsle : ∑ x ∈ (F b ∪ s.biUnion F) \ F b, g x ≤ ∑ x ∈ s.biUnion F, g x :=
        Finset.sum_le_sum_of_subset hsub1
      omega
    omega

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7EpochTracker.lean | Approved | 2026-12-07 -/
