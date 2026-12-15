/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.Section7TriangleGeometry
import CollatzAnalytic.Section7WhiteContraction
import CollatzAnalytic.Section7RenewalStopEquivB
import CollatzAnalytic.Section7Lemma79Vertical
import CollatzAnalytic.Section7StripCovering
import CollatzAnalytic.Section7Lemma710LargeTriangles
import CollatzAnalytic.Section7EpochSetup
import CollatzAnalytic.Section7EpochTracker

/-!
# `CollatzAnalytic.Section7EpochPigeonhole`
-/

namespace CollatzAnalytic

open scoped BigOperators
open MeasureTheory Filter Topology CollatzLean
noncomputable section
open Classical

theorem epoch_gap_step_sum_bound {n t_s L₀ C_max : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ}
    (htm : t_s + 2 * cs.length + 15 ≤ n) (hsmall : HasSmallJumps C_max cs)
    {x y : ℕ} (hxy : x < y) (hy : y < epochCount n t_s L₀ ξ cs) :
    epochWall n t_s L₀ ξ cs x < L₀ + 2 + (cs.take (epochStartStep n t_s L₀ ξ cs y)).sum ∧
      L₀ + 2 + (cs.take (epochStartStep n t_s L₀ ξ cs y)).sum - epochWall n t_s L₀ ξ cs x ≤
        (1 + whiteCount n t_s L₀ ξ cs + (y - x)) * C_max +
          ∑ z ∈ Finset.Ioo x y, epochWidth n t_s L₀ ξ cs z := by
  have hx := lt_trans hxy hy
  have hord_xy := epoch_order hxy hy
  have hebx := epochEndStep_bounds hx
  have heby := epochEndStep_bounds hy
  have hsy_lt := (epochStartStep_spec hy).1
  set ex := epochEndStep n t_s L₀ ξ cs x
  set sy := epochStartStep n t_s L₀ ξ cs y
  set wx := epochWall n t_s L₀ ξ cs x
  have hex_lt_len : ex < cs.length := by omega
  have hwx_lt_ex : wx < L₀ + 2 + (cs.take ex).sum := hebx.2.2.2 hex_lt_len
  have hico_xy := sum_take_sub_eq_sum_ico cs hord_xy (by omega)
  have hex_le_sy : (cs.take ex).sum ≤ (cs.take sy).sum := hico_xy.1
  have hwx_lt_sy : wx < L₀ + 2 + (cs.take sy).sum := by omega
  have he1_take : cs.take ex = cs.take (ex - 1) ++ [cs[ex - 1]] := by
    have := List.take_succ_eq_append_getElem (i := ex - 1) (l := cs) (by omega)
    simpa [show ex - 1 + 1 = ex by omega] using this
  have hcs_ex_le : cs[ex - 1] ≤ C_max := hsmall _ (List.getElem_mem _)
  have hex1_le_wx : L₀ + 2 + (cs.take (ex - 1)).sum ≤ wx := by
    by_cases hcase : ex - 1 = epochStartStep n t_s L₀ ξ cs x
    · rw [hcase]; change L₀ + 2 + (cs.take (epochStartStep n t_s L₀ ξ cs x)).sum ≤
        (L₀ + 2 + (cs.take (epochStartStep n t_s L₀ ξ cs x)).sum) + epochWidth n t_s L₀ ξ cs x; omega
    · exact hebx.2.2.1 (ex - 1) (by omega) (by omega)
  have h_exit_x : L₀ + 2 + (cs.take ex).sum - wx ≤ C_max := by
    rw [he1_take, List.sum_append, List.sum_singleton] at hwx_lt_ex ⊢; omega
  let I := Finset.Ico ex sy
  let Iw := I.filter fun i => isWhite n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ
  let Ie := I \ Iw
  let Z := Finset.Ioo x y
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
        unfold isEpochStartAt; simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hclr, by rw [hsteps, hcurL]; exact hblk⟩, rfl⟩
      rcases epochStartStep_eq_of_isStart hi_len his with ⟨hz_ec, hsz_eq⟩
      have heb := epochEndStep_bounds hz_ec
      have hx_lt_z : x < st.epCount := by
        by_contra hzx
        have hzx_le : st.epCount ≤ x := Nat.not_lt.mp hzx
        rcases eq_or_lt_of_le hzx_le with rfl | hltz
        · have := hebx.1; omega
        · have := epoch_order hltz hx; have := hebx.1; omega
      have hz_lt_y : st.epCount < y := by
        by_contra hyz
        have hyz_le : y ≤ st.epCount := Nat.not_lt.mp hyz
        rcases eq_or_lt_of_le hyz_le with rfl | hltz
        · omega
        · have := epoch_order hltz hz_ec; have := heby.1; omega
      exact Finset.mem_biUnion.mpr ⟨st.epCount, Finset.mem_Ioo.mpr ⟨hx_lt_z, hz_lt_y⟩,
        Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
    · have hclr_f : trkClear st = false := Bool.eq_false_iff.mpr hclr
      rcases runEpochTrk_not_clear_spec i (by omega) hclr_f with ⟨_, hz_ec, hwall, hs_lt, hi_le⟩
      set z := st.epCount - 1
      have hne_e : i ≠ epochEndStep n t_s L₀ ξ cs z := by
        intro h_eq
        have heb := epochEndStep_bounds hz_ec
        have hw_lt := heb.2.2.2 (by omega)
        rw [← h_eq] at hw_lt
        dsimp [trkClear] at hclr_f; rw [hwall, hcurL] at hclr_f
        simp [hw_lt] at hclr_f
      have hx_lt_z : x < z := by
        by_contra hzx
        have hzx_le : z ≤ x := Nat.not_lt.mp hzx
        rcases eq_or_lt_of_le hzx_le with rfl | hltz
        · omega
        · have := epoch_order hltz hx; omega
      have hz_lt_y : z < y := by
        by_contra hyz
        have hyz_le : y ≤ z := Nat.not_lt.mp hyz
        rcases eq_or_lt_of_le hyz_le with rfl | hltz
        · omega
        · have := epoch_order hltz hz_ec; have := heby.1; omega
      exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_Ioo.mpr ⟨hx_lt_z, hz_lt_y⟩,
        Finset.mem_Ico.mpr ⟨hs_lt.le, by omega⟩⟩
  have hIw_sum : ∑ i ∈ Iw, cs[i]! ≤ whiteCount n t_s L₀ ξ cs * C_max := by
    have hIw_le : Iw.card ≤ whiteCount n t_s L₀ ξ cs :=
      whiteCount_idx_ge cs Iw fun i hi => by
        have hm := Finset.mem_filter.mp hi
        have hib := Finset.mem_Ico.mp hm.1
        exact ⟨by omega, hm.2⟩
    have hle_c : ∑ i ∈ Iw, cs[i]! ≤ ∑ _i ∈ Iw, C_max := Finset.sum_le_sum fun i hi => by
      have hib := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
      rw [getElem!_pos cs i (by omega)]
      exact hsmall _ (List.getElem_mem _)
    rw [Finset.sum_const, smul_eq_mul] at hle_c
    exact le_trans hle_c (Nat.mul_le_mul_right C_max hIw_le)
  have hz_sum : ∀ z ∈ Z,
      ∑ i ∈ Finset.Ico (epochStartStep n t_s L₀ ξ cs z) (epochEndStep n t_s L₀ ξ cs z), cs[i]! ≤
        epochWidth n t_s L₀ ξ cs z + C_max := by
    intro z hz
    have hz_oo := Finset.mem_Ioo.mp hz
    have hz_ec : z < epochCount n t_s L₀ ξ cs := lt_trans hz_oo.2 hy
    have heb := epochEndStep_bounds hz_ec
    have he_lt_len : epochEndStep n t_s L₀ ξ cs z < cs.length := by
      have := epoch_order hz_oo.2 hy; omega
    rw [← (sum_take_sub_eq_sum_ico cs heb.1.le heb.2.1).2]
    set sz := epochStartStep n t_s L₀ ξ cs z
    set ez := epochEndStep n t_s L₀ ξ cs z
    have he1_take : cs.take ez = cs.take (ez - 1) ++ [cs[ez - 1]] := by
      have := List.take_succ_eq_append_getElem (i := ez - 1) (l := cs) (by omega)
      simpa [show ez - 1 + 1 = ez by omega] using this
    have hcs_ez_le : cs[ez - 1] ≤ C_max := hsmall _ (List.getElem_mem _)
    have hez1_le_w : (cs.take (ez - 1)).sum ≤ (cs.take sz).sum + epochWidth n t_s L₀ ξ cs z := by
      by_cases hcase : ez - 1 = sz
      · rw [hcase]; omega
      · have := heb.2.2.1 (ez - 1) (by omega) (by omega)
        have hweq : epochWall n t_s L₀ ξ cs z = L₀ + 2 + (cs.take sz).sum + epochWidth n t_s L₀ ξ cs z := rfl
        omega
    rw [he1_take, List.sum_append, List.sum_singleton]
    omega
  have hIe_sum : ∑ i ∈ Ie, cs[i]! ≤
      ∑ z ∈ Z, (epochWidth n t_s L₀ ξ cs z + C_max) := by
    calc ∑ i ∈ Ie, cs[i]! ≤
          ∑ i ∈ Z.biUnion (fun z => Finset.Ico (epochStartStep n t_s L₀ ξ cs z)
            (epochEndStep n t_s L₀ ξ cs z)), cs[i]! :=
          Finset.sum_le_sum_of_subset hie_sub
      _ ≤ ∑ z ∈ Z, ∑ i ∈ Finset.Ico (epochStartStep n t_s L₀ ξ cs z)
            (epochEndStep n t_s L₀ ξ cs z), cs[i]! :=
          finset_sum_biUnion_le_nat Z _ _
      _ ≤ ∑ z ∈ Z, (epochWidth n t_s L₀ ξ cs z + C_max) := Finset.sum_le_sum hz_sum
  have hI_split : ∑ i ∈ I, cs[i]! = ∑ i ∈ Iw, cs[i]! + ∑ i ∈ Ie, cs[i]! := by
    have hdisj : Disjoint Iw Ie := disjoint_sdiff_self_right
    have hunion : Iw ∪ Ie = I := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    rw [← hunion, Finset.sum_union hdisj]
  have hZ_sum_eq : ∑ z ∈ Z, (epochWidth n t_s L₀ ξ cs z + C_max) =
      (∑ z ∈ Z, epochWidth n t_s L₀ ξ cs z) + Z.card * C_max := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hZ_card : Z.card ≤ y - x := by
    dsimp [Z]; rw [Nat.card_Ioo]; omega
  have hI_eq := hico_xy.2
  have hle_total : (cs.take sy).sum - (cs.take ex).sum ≤
      (whiteCount n t_s L₀ ξ cs + (y - x)) * C_max + ∑ z ∈ Z, epochWidth n t_s L₀ ξ cs z := by
    have hc1 : Z.card * C_max ≤ (y - x) * C_max := Nat.mul_le_mul_right C_max hZ_card
    nlinarith [hI_eq, hI_split, hIw_sum, hIe_sum, hZ_sum_eq, hc1]
  refine ⟨hwx_lt_sy, ?_⟩
  have hadd_sum : L₀ + 2 + (cs.take sy).sum - wx =
      (L₀ + 2 + (cs.take ex).sum - wx) + ((cs.take sy).sum - (cs.take ex).sum) := by
    omega
  rw [hadd_sum]
  calc (L₀ + 2 + (cs.take ex).sum - wx) + ((cs.take sy).sum - (cs.take ex).sum)
      ≤ C_max + ((whiteCount n t_s L₀ ξ cs + (y - x)) * C_max + ∑ z ∈ Z, epochWidth n t_s L₀ ξ cs z) :=
        Nat.add_le_add h_exit_x hle_total
    _ = (1 + whiteCount n t_s L₀ ξ cs + (y - x)) * C_max + ∑ z ∈ Z, epochWidth n t_s L₀ ξ cs z := by ring

def epochGap (n t_s L₀ C_max : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) (x y : ℕ) : ℕ :=
  (L₀ + 2 + (cs.take (epochStartStep n t_s L₀ ξ cs y)).sum - epochWall n t_s L₀ ξ cs x) / C_max + 1

theorem epochGap_spec {n t_s L₀ C_max : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ}
    (hC1 : 1 ≤ C_max) (htm : t_s + 2 * cs.length + 15 ≤ n) (hsmall : HasSmallJumps C_max cs)
    {x y : ℕ} (hxy : x < y) (hy : y < epochCount n t_s L₀ ξ cs) :
    L₀ + 2 + (cs.take (epochStartStep n t_s L₀ ξ cs y)).sum - epochWall n t_s L₀ ξ cs x ≤
        C_max * epochGap n t_s L₀ C_max ξ cs x y ∧
      epochGap n t_s L₀ C_max ξ cs x y ≤
        2 + whiteCount n t_s L₀ ξ cs + epochCount n t_s L₀ ξ cs +
          ∑ z ∈ Finset.Ioo x y, epochWidth n t_s L₀ ξ cs z := by
  have hgb := epoch_gap_step_sum_bound htm hsmall hxy hy
  set gap := L₀ + 2 + (cs.take (epochStartStep n t_s L₀ ξ cs y)).sum - epochWall n t_s L₀ ξ cs x
  have hlt_div : gap < (gap / C_max + 1) * C_max := by
    have h := Nat.lt_div_mul_add (a := gap) (by omega : 0 < C_max)
    ring_nf at h ⊢; omega
  have hle_div : (gap / C_max) * C_max ≤ gap := by
    have := Nat.div_mul_le_self gap C_max; omega
  have h_quot : gap / C_max ≤ 1 + whiteCount n t_s L₀ ξ cs + (y - x) +
      ∑ z ∈ Finset.Ioo x y, epochWidth n t_s L₀ ξ cs z := by
    set S := 1 + whiteCount n t_s L₀ ξ cs + (y - x)
    set W := ∑ z ∈ Finset.Ioo x y, epochWidth n t_s L₀ ξ cs z
    have hW_le : W ≤ W * C_max := Nat.le_mul_of_pos_right W hC1
    have h_mul : (gap / C_max) * C_max ≤ (S + W) * C_max := by
      calc (gap / C_max) * C_max ≤ gap := hle_div
        _ ≤ S * C_max + W := hgb.2
        _ ≤ S * C_max + W * C_max := by omega
        _ = (S + W) * C_max := by ring
    exact (Nat.mul_le_mul_right_iff hC1).mp h_mul
  refine ⟨by dsimp [epochGap]; rw [mul_comm C_max]; exact hlt_div.le, ?_⟩
  dsimp [epochGap, gap] at h_quot ⊢
  have hy_le : y - x ≤ epochCount n t_s L₀ ξ cs := by omega
  omega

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

def treeThresh (B u : ℕ) : ℕ :=
  B ^ (u + 1)

def AbstractLogGoodPair (B C_max S_log : ℕ) (d : ℕ → ℕ) (G : ℕ → ℕ → ℕ) (x y : ℕ) : Prop :=
  x < y ∧ B ^ 2 ≤ d x ∧ 4 * C_max * S_log * G x y ≤ Nat.sqrt (d x) ∧
    4 * C_max * S_log * G x y ≤ d y

theorem abstract_binary_tree_dichotomy (K_gap C_max S_log : ℕ)
    (hK : 1 ≤ K_gap) (hC : 1 ≤ C_max) (hS : 1 ≤ S_log)
    (d : ℕ → ℕ) (G : ℕ → ℕ → ℕ) (q_ep : ℕ) (hq : q_ep ≤ K_gap)
    (hG_bd : ∀ a b, a < b → b ≤ q_ep → G a b ≤ K_gap + ∑ j ∈ Finset.Ioo a b, d j) :
    ∀ u l r : ℕ, l < r → r ≤ q_ep →
      (∀ x y, l ≤ x → x < y → y ≤ r → ¬ AbstractLogGoodPair (8 * K_gap * C_max * S_log) C_max S_log d G x y) →
      (treeThresh (8 * K_gap * C_max * S_log) u) ^ 2 ≤ d l →
      treeThresh (8 * K_gap * C_max * S_log) u ≤ d r →
      fTree u ≤ r - l := by
  set B : ℕ := 8 * K_gap * C_max * S_log
  have hB8 : 8 ≤ B := by
    have hKCS : 1 ≤ K_gap * C_max * S_log := Nat.mul_pos (Nat.mul_pos hK hC) hS
    change 8 ≤ 8 * K_gap * C_max * S_log
    nlinarith
  have hB1 : 1 ≤ B := by omega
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
        have hsum_le : ∑ j ∈ Finset.Ioo l r, d j ≤ (Finset.Ioo l r).card * treeThresh B (n + 1) := by
          refine Finset.sum_le_card_nsmul _ _ _ fun j hj => Nat.le_of_lt (hnone j hj)
        have hcard : (Finset.Ioo l r).card ≤ K_gap := by rw [Nat.card_Ioo]; omega
        have hT1 : 1 ≤ treeThresh B (n + 1) := Nat.one_le_pow _ _ hB1
        have hGlr : G l r ≤ 2 * K_gap * treeThresh B (n + 1) := by
          have h1 := hG_bd l r hlt hrq
          have h2 : (Finset.Ioo l r).card * treeThresh B (n + 1) ≤ K_gap * treeThresh B (n + 1) :=
            Nat.mul_le_mul_right _ hcard
          nlinarith
        have hmul_le : 4 * C_max * S_log * G l r ≤ treeThresh B (n + 2) := by
          have h3 : 4 * C_max * S_log * G l r ≤ 4 * C_max * S_log * (2 * K_gap * treeThresh B (n + 1)) :=
            Nat.mul_le_mul_left _ hGlr
          have hBeq : treeThresh B (n + 2) = B * treeThresh B (n + 1) := by simp [treeThresh, pow_succ']
          have hrw : 4 * C_max * S_log * (2 * K_gap * treeThresh B (n + 1)) =
              (8 * K_gap * C_max * S_log) * treeThresh B (n + 1) := by ring
          rw [hrw] at h3
          simpa [B, hBeq] using h3
        have hdl_sqrt : treeThresh B (n + 2) ≤ Nat.sqrt (d l) := by
          rw [Nat.le_sqrt]; simpa [sq] using hdl
        have hB2_le : B ^ 2 ≤ d l := by
          have hp : B ≤ treeThresh B (n + 2) := by
            simpa [treeThresh] using Nat.pow_le_pow_right hB1 (show 1 ≤ n + 3 by omega)
          exact le_trans (Nat.pow_le_pow_left hp 2) hdl
        exact hno l r le_rfl hlt le_rfl ⟨hlt, hB2_le, le_trans hmul_le hdl_sqrt, le_trans hmul_le hdr⟩
      rcases hc_ex with ⟨c, hc_mem, hdc⟩
      have hlc : l < c := (Finset.mem_Ioo.mp hc_mem).1
      have hcr : c < r := (Finset.mem_Ioo.mp hc_mem).2
      have hT_mono : treeThresh B (n + 1) ≤ treeThresh B (n + 2) := Nat.pow_le_pow_right hB1 (by omega)
      have hdl_sub : (treeThresh B (n + 1)) ^ 2 ≤ d l := le_trans (Nat.pow_le_pow_left hT_mono 2) hdl
      have hf1 : fTree (n + 1) ≤ c - l :=
        ih (n + 1) (by omega) l c hlc (by omega)
          (fun x y hx hxy hy => hno x y hx hxy (by omega)) hdl_sub hdc
      have hT_half : (treeThresh B (n / 2)) ^ 2 ≤ treeThresh B (n + 1) := by
        simp only [treeThresh, ← pow_mul]
        exact Nat.pow_le_pow_right hB1 (by omega)
      have hdc_sub : (treeThresh B (n / 2)) ^ 2 ≤ d c := le_trans hT_half hdc
      have hdr_sub : treeThresh B (n / 2) ≤ d r :=
        le_trans (Nat.pow_le_pow_right hB1 (by omega)) hdr
      have hf2 : fTree (n / 2) ≤ r - c :=
        ih (n / 2) (by omega) c r hcr hrq
          (fun x y hx hxy hy => hno x y (by omega) hxy hy) hdc_sub hdr_sub
      simp only [fTree]; omega

theorem abstract_good_pair_exists (K_gap C_max S_log : ℕ)
    (hK : 1 ≤ K_gap) (hC : 1 ≤ C_max) (hS : 1 ≤ S_log)
    (d : ℕ → ℕ) (G : ℕ → ℕ → ℕ) (q_ep u : ℕ)
    (hl_lt_r : 0 < q_ep) (hq : q_ep ≤ K_gap)
    (hG_bd : ∀ a b, a < b → b ≤ q_ep → G a b ≤ K_gap + ∑ j ∈ Finset.Ioo a b, d j)
    (hu : 16 * K_gap < u ^ 2)
    (l r : ℕ) (hlr : l < r) (hrq : r ≤ q_ep)
    (hdl : (treeThresh (8 * K_gap * C_max * S_log) u) ^ 2 ≤ d l)
    (hdr : treeThresh (8 * K_gap * C_max * S_log) u ≤ d r) :
    ∃ x y, l ≤ x ∧ x < y ∧ y ≤ r ∧ AbstractLogGoodPair (8 * K_gap * C_max * S_log) C_max S_log d G x y := by
  by_contra hnone
  push Not at hnone
  have hf := abstract_binary_tree_dichotomy K_gap C_max S_log hK hC hS d G q_ep hq hG_bd u l r hlr hrq hnone hdl hdr
  have h16 := sixteen_mul_fTree_ge_sq u
  have hrl : r - l ≤ K_gap := by omega
  nlinarith

theorem stage_pigeonhole_good_pair {N t_s L₀ m_s k_s R_stage B_skip C_max S_log L₂ u_star : ℕ}
    {ξ : ZMod (3 ^ N)} (hξ : ¬ 3 ∣ ξ.val)
    {cs : List ℕ} (hlen : cs.length = m_s) (h2 : ∀ c ∈ cs, 2 ≤ c)
    (hkt : t_s + k_s = N) (hms_eq : m_s = (99 * k_s) / 200)
    (hk_big : 20000 ≤ k_s)
    (hL2 : 2 ≤ L₂) (hC1 : 1 ≤ C_max) (hS1 : 1 ≤ S_log)
    (h_white : whiteCount N t_s L₀ ξ cs < R_stage)
    (h_tri : triangleExitCount N t_s L₀ ξ cs < 2 + 2 * R_stage + B_skip)
    (h_small : HasSmallJumps C_max cs)
    (h_sub : SubintervalGood L₂ m_s cs)
    (K_ep B : ℕ)
    (hKep_eq : K_ep = 4 + 4 * R_stage + B_skip)
    (hB_eq : B = 16 * K_ep * C_max * S_log)
    (hu_gt : 32 * K_ep < u_star ^ 2)
    (hm_thresh : K_ep * ((treeThresh B u_star) ^ 2 + 1) ≤ m_s / 200)
    (hdev_thresh : (Nat.sqrt m_s : ℝ) * (L₂ : ℝ) + ((C_max + 4) * L₂ ^ 3 : ℝ) ≤ (k_s : ℝ) / 100) :
    ∃ x y, x < y ∧ y < epochCount N t_s L₀ ξ cs ∧ epochCount N t_s L₀ ξ cs ≤ K_ep ∧
      AbstractLogGoodPair B C_max S_log (epochWidth N t_s L₀ ξ cs)
        (epochGap N t_s L₀ C_max ξ cs) x y := by
  have htm : t_s + 2 * cs.length + 15 ≤ N := by omega
  have hKep_ge : 4 ≤ K_ep := by omega
  have hec_le : epochCount N t_s L₀ ξ cs ≤ 1 + whiteCount N t_s L₀ ξ cs + triangleExitCount N t_s L₀ ξ cs :=
    epochCount_le_one_add_white_add_tri hξ cs htm
  have hec_le_K : epochCount N t_s L₀ ξ cs ≤ K_ep := by omega
  let W₀ : ℕ := treeThresh B u_star
  have hKm : K_ep * W₀ ^ 2 + K_ep ≤ m_s / 200 := by
    dsimp [W₀]; linarith [hm_thresh]
  let A_l : ℕ := m_s / 100
  have hAl_le : A_l ≤ cs.length := by omega
  have hcov_l := @epoch_interval_covering N t_s L₀ ξ cs htm 0 A_l (Nat.zero_le A_l) hAl_le
  let S_l := (Finset.range (epochCount N t_s L₀ ξ cs)).filter
    fun z => 0 < epochEndStep N t_s L₀ ξ cs z ∧ epochStartStep N t_s L₀ ξ cs z < A_l
  have hex_l : ∃ l ∈ S_l, W₀ ^ 2 ≤ epochWidth N t_s L₀ ξ cs l := by
    by_contra hnot
    push Not at hnot
    have hsum_le : ∑ z ∈ S_l, (epochEndStep N t_s L₀ ξ cs z - epochStartStep N t_s L₀ ξ cs z) ≤
        S_l.card * W₀ ^ 2 := by
      calc ∑ z ∈ S_l, (epochEndStep N t_s L₀ ξ cs z - epochStartStep N t_s L₀ ξ cs z)
          ≤ ∑ z ∈ S_l, (epochWidth N t_s L₀ ξ cs z + 1) := Finset.sum_le_sum fun z hz =>
            epoch_width_step_bound h2 (Finset.mem_range.mp (Finset.mem_filter.mp hz).1)
        _ ≤ ∑ _z ∈ S_l, W₀ ^ 2 := Finset.sum_le_sum fun z hz => by have := hnot z hz; omega
        _ = S_l.card * W₀ ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
    have hSl_card : S_l.card ≤ K_ep := le_trans (Finset.card_le_card (Finset.filter_subset _ _))
      (by simpa using hec_le_K)
    have h2m : S_l.card * W₀ ^ 2 ≤ K_ep * W₀ ^ 2 := Nat.mul_le_mul_right _ hSl_card
    have hR_le : R_stage ≤ K_ep := by omega
    dsimp only [A_l, S_l] at hcov_l hsum_le h2m
    omega
  rcases hex_l with ⟨l, hl_mem, hdl⟩
  have hl_ec : l < epochCount N t_s L₀ ξ cs := Finset.mem_range.mp (Finset.mem_filter.mp hl_mem).1
  have hl_s_lt : epochStartStep N t_s L₀ ξ cs l < A_l := (Finset.mem_filter.mp hl_mem).2.2
  have hdev_r : ∀ {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m_s),
      |(((cs.drop i).take (j - i)).sum : ℝ) - 4 * ((j - i : ℕ) : ℝ)| ≤ (k_s : ℝ) / 100 := by
    intro i j hij hj
    have hda := subinterval_dev_all h_small h_sub hij hj
    have hsq_le : (Nat.sqrt (j - i) : ℝ) ≤ (Nat.sqrt m_s : ℝ) :=
      by exact_mod_cast Nat.sqrt_le_sqrt (by omega : j - i ≤ m_s)
    have hL2_nn : (0 : ℝ) ≤ (L₂ : ℝ) := by positivity
    nlinarith
  set sl := epochStartStep N t_s L₀ ξ cs l
  have hst_l := (epochStartStep_spec hl_ec).2
  have hblk_l : isBlack N (N - (t_s + 2 * sl)) (L₀ + 2 + (cs.take sl).sum) ξ := by
    unfold isEpochStartAt at hst_l
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hst_l
    have hsteps : (runEpochTrk N t_s L₀ ξ (cs.take sl)).steps = sl :=
      (runEpochTrk_steps N t_s L₀ ξ (cs.take sl)).trans
        (List.length_take_of_le (epochStartStep_spec hl_ec).1.le)
    have hcurL : (runEpochTrk N t_s L₀ ξ (cs.take sl)).curL = L₀ + 2 + (cs.take sl).sum :=
      runEpochTrk_curL N t_s L₀ ξ (cs.take sl)
    have hb := hst_l.1.2
    rw [hsteps, hcurL] at hb
    exact hb
  set kl := N - (t_s + 2 * sl)
  set Ll := L₀ + 2 + (cs.take sl).sum
  have hkl_13 : 13 ≤ kl := by omega
  have hkl_le : kl ≤ N := by omega
  have h5dl := black_pointVal2_five_lt_eight_k hkl_13 hkl_le hξ hblk_l
  set j_r : ℕ := (99 * m_s) / 100
  have hjr_le : j_r ≤ cs.length := by omega
  have hwl_lt_jr : epochWall N t_s L₀ ξ cs l < L₀ + 2 + (cs.take j_r).sum := by
    have hdev_sl := hdev_r (Nat.zero_le sl) (by omega)
    have hdev_jr := hdev_r (Nat.zero_le j_r) (by omega)
    simp only [List.drop_zero, Nat.sub_zero] at hdev_sl hdev_jr
    have hsl_sum_r : ((cs.take sl).sum : ℝ) ≤ 4 * (sl : ℝ) + (k_s : ℝ) / 100 := by
      linarith [(abs_le.mp hdev_sl).2]
    have hjr_sum_r : 4 * (j_r : ℝ) - (k_s : ℝ) / 100 ≤ ((cs.take j_r).sum : ℝ) := by
      linarith [(abs_le.mp hdev_jr).1]
    have hsl_r : (sl : ℝ) ≤ (k_s : ℝ) / 200 := by
      have h1 : 200 * sl ≤ k_s := by omega
      exact_mod_cast (by linarith [show (200 : ℝ) * (sl : ℝ) ≤ (k_s : ℝ) from by exact_mod_cast h1])
    have hdl_r : (pointVal2 N kl Ll ξ : ℝ) ≤ (8 * (k_s : ℝ)) / 5 := by
      have h1 : 5 * pointVal2 N kl Ll ξ ≤ 8 * k_s := by omega
      have h1r : 5 * (pointVal2 N kl Ll ξ : ℝ) ≤ 8 * (k_s : ℝ) := by exact_mod_cast h1
      linarith
    have hjr_r : 4 * (j_r : ℝ) ≥ 1.94 * (k_s : ℝ) := by
      have h1 : 194 * k_s ≤ 400 * j_r := by omega
      have h1r : 194 * (k_s : ℝ) ≤ 400 * (j_r : ℝ) := by exact_mod_cast h1
      linarith
    have hlt_r : ((cs.take sl).sum : ℝ) + (pointVal2 N kl Ll ξ : ℝ) < ((cs.take j_r).sum : ℝ) := by
      have hk_pos : (0 : ℝ) < k_s := by exact_mod_cast (by omega : 0 < k_s)
      linarith
    have hlt_nat : (cs.take sl).sum + pointVal2 N kl Ll ξ < (cs.take j_r).sum := by exact_mod_cast hlt_r
    change Ll + pointVal2 N kl Ll ξ < L₀ + 2 + (cs.take j_r).sum
    omega
  have hsl_lt_jr : sl < j_r := by dsimp [j_r, A_l] at hl_s_lt ⊢; omega
  have hel_le_jr : epochEndStep N t_s L₀ ξ cs l ≤ j_r := by
    unfold epochEndStep; dsimp only
    set w := epochWall N t_s L₀ ξ cs l
    set E := (Finset.range (cs.length + 1)).filter fun j =>
      sl < j ∧ (w < L₀ + 2 + (cs.take j).sum ∨ j = cs.length)
    have hjr_mem : j_r ∈ E := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hsl_lt_jr, Or.inl hwl_lt_jr⟩
    have hne : E.Nonempty := ⟨j_r, hjr_mem⟩
    simp only [hne, ↓reduceDIte]
    exact Finset.min'_le E j_r hjr_mem
  have hcov_r := @epoch_interval_covering N t_s L₀ ξ cs htm (epochEndStep N t_s L₀ ξ cs l) cs.length
    (by omega) (show cs.length ≤ cs.length from le_rfl)
  let S_r := (Finset.range (epochCount N t_s L₀ ξ cs)).filter
    fun z => epochEndStep N t_s L₀ ξ cs l < epochEndStep N t_s L₀ ξ cs z ∧
      epochStartStep N t_s L₀ ξ cs z < cs.length
  have hex_r : ∃ r ∈ S_r, W₀ ≤ epochWidth N t_s L₀ ξ cs r := by
    by_contra hnot
    push Not at hnot
    have hsum_le : ∑ z ∈ S_r, (epochEndStep N t_s L₀ ξ cs z - epochStartStep N t_s L₀ ξ cs z) ≤
        S_r.card * W₀ := by
      calc ∑ z ∈ S_r, (epochEndStep N t_s L₀ ξ cs z - epochStartStep N t_s L₀ ξ cs z)
          ≤ ∑ z ∈ S_r, (epochWidth N t_s L₀ ξ cs z + 1) := Finset.sum_le_sum fun z hz =>
            epoch_width_step_bound h2 (Finset.mem_range.mp (Finset.mem_filter.mp hz).1)
        _ ≤ ∑ _z ∈ S_r, W₀ := Finset.sum_le_sum fun z hz => by have := hnot z hz; omega
        _ = S_r.card * W₀ := by rw [Finset.sum_const, smul_eq_mul]
    have hSr_card : S_r.card ≤ K_ep := le_trans (Finset.card_le_card (Finset.filter_subset _ _))
      (by simpa using hec_le_K)
    have hW_le_W2 : W₀ ≤ W₀ ^ 2 := Nat.le_self_pow (by decide) W₀
    have h2m : S_r.card * W₀ ≤ K_ep * W₀ ^ 2 := Nat.mul_le_mul hSr_card hW_le_W2
    have hR_le : R_stage ≤ K_ep := by omega
    dsimp only [S_r] at hcov_r hsum_le h2m
    dsimp only [j_r] at hel_le_jr
    omega
  rcases hex_r with ⟨r, hr_mem, hdr⟩
  have hr_ec : r < epochCount N t_s L₀ ξ cs := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1
  have hel_lt_er : epochEndStep N t_s L₀ ξ cs l < epochEndStep N t_s L₀ ξ cs r :=
    (Finset.mem_filter.mp hr_mem).2.1
  have hl_lt_r : l < r := by
    by_contra hnot
    rcases eq_or_lt_of_le (Nat.not_lt.mp hnot) with rfl | hrl
    · exact Nat.lt_irrefl _ hel_lt_er
    · have := epoch_order hrl hl_ec
      have := (epochEndStep_bounds hl_ec).1
      omega
  have hKgap_eq : B = 8 * (2 * K_ep) * C_max * S_log := by rw [hB_eq]; ring
  have hG_bd : ∀ a b, a < b → b ≤ epochCount N t_s L₀ ξ cs - 1 →
      epochGap N t_s L₀ C_max ξ cs a b ≤ 2 * K_ep + ∑ j ∈ Finset.Ioo a b, epochWidth N t_s L₀ ξ cs j := by
    intro a b hab hb
    have hb_ec : b < epochCount N t_s L₀ ξ cs := by omega
    have hgs := epochGap_spec hC1 htm h_small hab hb_ec
    omega
  dsimp only [W₀] at hdl hdr
  rw [hKgap_eq] at hdl hdr ⊢
  rcases abstract_good_pair_exists (2 * K_ep) C_max S_log (by omega) hC1 hS1
    (epochWidth N t_s L₀ ξ cs) (epochGap N t_s L₀ C_max ξ cs) (epochCount N t_s L₀ ξ cs - 1) u_star
    (by omega) (by omega) hG_bd (by omega : 16 * (2 * K_ep) < u_star ^ 2) l r hl_lt_r (by omega) hdl hdr with
    ⟨x, y, _, hxy, hy_le, hgood⟩
  exact ⟨x, y, hxy, by omega, hec_le_K, hgood⟩

noncomputable def kc710 : ℕ :=
  Classical.choose tao_lemma_7_10_large_triangles

noncomputable def c1_710 : ℝ :=
  Classical.choose (Classical.choose_spec tao_lemma_7_10_large_triangles)

theorem c1_710_pos : 0 < c1_710 :=
  (Classical.choose_spec (Classical.choose_spec tao_lemma_7_10_large_triangles)).2.1

theorem h710_spec :
    ∀ {n k_x l_x T C_max D_y L_cut m_rem : ℕ} {ξ : ZMod (3 ^ n)},
      k_x ≤ n → 2 * m_rem + 15 ≤ k_x → ¬ 3 ∣ ξ.val → isBlack n k_x l_x ξ →
      1 ≤ T → 2 ≤ C_max → 2 * T ≤ D_y → 8 ≤ D_y → 1 ≤ L_cut →
      4 * (kc710 * L_cut * (Nat.sqrt (pointVal2 n k_x l_x ξ + 1) + 1)) + 4 * T ≤
        pointVal2 n k_x l_x ξ →
      geomPairTupleExpect m_rem (fun rem =>
          if HitLargeTriangle n k_x l_x T C_max D_y m_rem ξ rem then (1 : ℝ) else 0) ≤
        c1_710 * ((T * (C_max + 1) : ℕ) : ℝ) *
            (1 / Real.sqrt (pointVal2 n k_x l_x ξ + 1 : ℝ) + (L_cut : ℝ) / (D_y : ℝ)) +
          c1_710 * (((pointVal2 n k_x l_x ξ + 1) * T : ℕ) : ℝ) *
            Real.exp (-((L_cut : ℝ) ^ 2)) :=
  (Classical.choose_spec (Classical.choose_spec tao_lemma_7_10_large_triangles)).2.2

def PairBadCond (N t_s L₀ m_s C_max S_log L₂ K_ep B : ℕ) (ξ : ZMod (3 ^ N))
    (x y M_gap D_y : ℕ) (cs : List ℕ) : Prop :=
  x < y ∧ y < epochCount N t_s L₀ ξ cs ∧ epochCount N t_s L₀ ξ cs ≤ K_ep ∧
    HasSmallJumps C_max cs ∧ SubintervalGood L₂ m_s cs ∧
    AbstractLogGoodPair B C_max S_log (epochWidth N t_s L₀ ξ cs)
      (epochGap N t_s L₀ C_max ξ cs) x y ∧
    1 ≤ M_gap ∧ epochGap N t_s L₀ C_max ξ cs x y ≤ M_gap ∧
    (M_gap = 1 ∨ M_gap < 2 * epochGap N t_s L₀ C_max ξ cs x y) ∧
    D_y ≤ epochWidth N t_s L₀ ξ cs y ∧ epochWidth N t_s L₀ ξ cs y < 2 * D_y

theorem epochStartStep_append_eq {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} (z : ℕ)
    (pref rem : List ℕ) (hz : z < epochCount n t_s L₀ ξ (pref ++ rem))
    (hrem_ne : rem ≠ [])
    (hstop : isEpochStartAt n t_s L₀ ξ z pref = true) :
    epochStartStep n t_s L₀ ξ (pref ++ rem) z = pref.length := by
  have hlt : pref.length < (pref ++ rem).length := by
    cases rem with
    | nil => exact absurd rfl hrem_ne
    | cons _ _ => simp
  have htake : (pref ++ rem).take pref.length = pref := by simp
  exact (epochStartStep_eq_of_isStart hlt (by rwa [htake])).2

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

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7EpochPigeonhole.lean | Approved | 2026-12-07 -/
