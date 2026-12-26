/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCSection7EpochTrackerBase

/-!
# Odd-`c` Section 7 Epoch-Gap Bound & Good-Pair Pigeonhole

Ports `epoch_gap_step_sum_bound`, `epochGap_spec`, and `stage_pigeonhole_good_pair` from
`CollatzAnalytic.Section7EpochPigeonhole` into `PostTaoBridge` for arbitrary `c : ℤ` with
`c % 3 ≠ 0`.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCSection7StagePigeonholeBase

open scoped BigOperators
open PostTaoBridge.OddCSection7TriangleGeometryBase
open PostTaoBridge.OddCSection7PairExpectationBase
open PostTaoBridge.OddCSection7WhiteContractionCore
open PostTaoBridge.OddCSection7PairCombinatorsBase
open PostTaoBridge.OddCSection7PairCombinatorsCore
open PostTaoBridge.OddCSection7WallCoordinatesBase
open PostTaoBridge.OddCSection7Lemma79Base
open PostTaoBridge.OddCSection7EpochPigeonholeCore
open PostTaoBridge.OddCSection7EpochTrackerBase

noncomputable section
open Classical

theorem epoch_gap_step_sum_bound_c {c : ℤ} {n t_s L₀ C_max : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ}
    (htm : t_s + 2 * cs.length + 15 ≤ n) (hsmall : HasSmallJumps C_max cs)
    {x y : ℕ} (hxy : x < y) (hy : y < epochCountC c n t_s L₀ ξ cs) :
    epochWallC c n t_s L₀ ξ cs x < L₀ + 2 + (cs.take (epochStartStepC c n t_s L₀ ξ cs y)).sum ∧
      L₀ + 2 + (cs.take (epochStartStepC c n t_s L₀ ξ cs y)).sum - epochWallC c n t_s L₀ ξ cs x ≤
        (1 + whiteCountC c n t_s L₀ ξ cs + (y - x)) * C_max +
          ∑ z ∈ Finset.Ioo x y, epochWidthC c n t_s L₀ ξ cs z := by
  have hx := lt_trans hxy hy
  have hord_xy := epoch_order_c hxy hy
  have hebx := epochEndStepC_bounds hx
  have heby := epochEndStepC_bounds hy
  have hsy_lt := (epochStartStepC_spec hy).1
  set ex := epochEndStepC c n t_s L₀ ξ cs x
  set sy := epochStartStepC c n t_s L₀ ξ cs y
  set wx := epochWallC c n t_s L₀ ξ cs x
  have hwx_lt_ex : wx < L₀ + 2 + (cs.take ex).sum := hebx.2.2.2 (by omega)
  have hico_xy := sum_take_sub_eq_sum_ico cs hord_xy (by omega)
  have hwx_lt_sy : wx < L₀ + 2 + (cs.take sy).sum := by omega
  have he1_take : cs.take ex = cs.take (ex - 1) ++ [cs[ex - 1]] := by
    simpa [show ex - 1 + 1 = ex by omega] using
      List.take_succ_eq_append_getElem (i := ex - 1) (l := cs) (by omega)
  have hcs_ex_le : cs[ex - 1] ≤ C_max := hsmall _ (List.getElem_mem _)
  have hex1_le_wx : L₀ + 2 + (cs.take (ex - 1)).sum ≤ wx := by
    by_cases hcase : ex - 1 = epochStartStepC c n t_s L₀ ξ cs x
    · rw [hcase]; dsimp [wx, epochWallC]; omega
    · exact hebx.2.2.1 (ex - 1) (by omega) (by omega)
  have h_exit_x : L₀ + 2 + (cs.take ex).sum - wx ≤ C_max := by
    rw [he1_take, List.sum_append, List.sum_singleton] at hwx_lt_ex ⊢; omega
  let I := Finset.Ico ex sy
  let Iw := I.filter fun i => isWhiteC c n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ
  let Ie := I \ Iw
  let Z := Finset.Ioo x y
  have hie_sub : Ie ⊆ Z.biUnion (fun z => Finset.Ico (epochStartStepC c n t_s L₀ ξ cs z)
      (epochEndStepC c n t_s L₀ ξ cs z)) := by
    intro i hi
    rcases Finset.mem_sdiff.mp hi with ⟨hiI, hinw⟩
    have hib := Finset.mem_Ico.mp hiI
    have hblk : isBlackC c n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ :=
      (isBlackC_or_isWhiteC c (by omega) (Nat.sub_le _ _) ξ).resolve_right
        fun hw => hinw (Finset.mem_filter.mpr ⟨hiI, hw⟩)
    set st := runEpochTrkC c n t_s L₀ ξ (cs.take i)
    have hsteps : st.steps = i :=
      (runEpochTrkC_steps c n t_s L₀ ξ _).trans (List.length_take_of_le (by omega))
    have hcurL : st.curL = L₀ + 2 + (cs.take i).sum := runEpochTrkC_curL c n t_s L₀ ξ _
    by_cases hclr : trkClear st = true
    · have his : isEpochStartAtC c n t_s L₀ ξ st.epCount (cs.take i) = true := by
        unfold isEpochStartAtC; simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hclr, by rw [hsteps, hcurL]; exact hblk⟩, rfl⟩
      rcases epochStartStepC_eq_of_isStart (by omega) his with ⟨hz_ec, hsz_eq⟩
      have heb := epochEndStepC_bounds hz_ec
      have hx_lt_z : x < st.epCount := by
        by_contra hzx
        rcases eq_or_lt_of_le (Nat.not_lt.mp hzx) with rfl | hltz
        · have := hebx.1; omega
        · have := epoch_order_c hltz hx; have := hebx.1; omega
      have hz_lt_y : st.epCount < y := by
        by_contra hyz
        rcases eq_or_lt_of_le (Nat.not_lt.mp hyz) with rfl | hltz
        · omega
        · have := epoch_order_c hltz hz_ec; have := heby.1; omega
      exact Finset.mem_biUnion.mpr ⟨st.epCount, Finset.mem_Ioo.mpr ⟨hx_lt_z, hz_lt_y⟩,
        Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
    · have hclr_f : trkClear st = false := Bool.eq_false_iff.mpr hclr
      rcases runEpochTrkC_not_clear_spec i (by omega) hclr_f with ⟨_, hz_ec, hact, hwall, hs_lt, hi_le⟩
      set z := st.epCount - 1
      have hne_e : i ≠ epochEndStepC c n t_s L₀ ξ cs z := fun heq => by
        have hw_lt := (epochEndStepC_bounds hz_ec).2.2.2 (by omega)
        rw [← heq] at hw_lt
        dsimp [trkClear] at hclr_f; rw [hact, hwall, hcurL] at hclr_f; simp [hw_lt] at hclr_f
      have hx_lt_z : x < z := by
        by_contra hzx
        rcases eq_or_lt_of_le (Nat.not_lt.mp hzx) with rfl | hltz
        · omega
        · have := epoch_order_c hltz hx; omega
      have hz_lt_y : z < y := by
        by_contra hyz
        rcases eq_or_lt_of_le (Nat.not_lt.mp hyz) with rfl | hltz
        · omega
        · have := epoch_order_c hltz hz_ec; have := heby.1; omega
      exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_Ioo.mpr ⟨hx_lt_z, hz_lt_y⟩,
        Finset.mem_Ico.mpr ⟨hs_lt.le, by omega⟩⟩
  have hIw_sum : ∑ i ∈ Iw, cs[i]! ≤ whiteCountC c n t_s L₀ ξ cs * C_max := by
    have hIw_le : Iw.card ≤ whiteCountC c n t_s L₀ ξ cs :=
      whiteCountC_idx_ge cs Iw fun i hi => by
        have hm := Finset.mem_filter.mp hi
        exact ⟨by have := Finset.mem_Ico.mp hm.1; omega, hm.2⟩
    have hle_c : ∑ i ∈ Iw, cs[i]! ≤ Iw.card * C_max :=
      (Finset.sum_le_sum fun i hi => by
        have hib := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
        rw [getElem!_pos cs i (by omega)]; exact hsmall _ (List.getElem_mem _)).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul])
    exact hle_c.trans (Nat.mul_le_mul_right C_max hIw_le)
  have hz_sum : ∀ z ∈ Z,
      ∑ i ∈ Finset.Ico (epochStartStepC c n t_s L₀ ξ cs z) (epochEndStepC c n t_s L₀ ξ cs z), cs[i]! ≤
        epochWidthC c n t_s L₀ ξ cs z + C_max := by
    intro z hz
    have hz_oo := Finset.mem_Ioo.mp hz
    have hz_ec : z < epochCountC c n t_s L₀ ξ cs := lt_trans hz_oo.2 hy
    have heb := epochEndStepC_bounds hz_ec
    have he_lt_len : epochEndStepC c n t_s L₀ ξ cs z < cs.length := by
      have := epoch_order_c hz_oo.2 hy; omega
    rw [← (sum_take_sub_eq_sum_ico cs heb.1.le heb.2.1).2]
    set sz := epochStartStepC c n t_s L₀ ξ cs z
    set ez := epochEndStepC c n t_s L₀ ξ cs z
    have he1_take : cs.take ez = cs.take (ez - 1) ++ [cs[ez - 1]] := by
      simpa [show ez - 1 + 1 = ez by omega] using
        List.take_succ_eq_append_getElem (i := ez - 1) (l := cs) (by omega)
    have hcs_ez_le : cs[ez - 1] ≤ C_max := hsmall _ (List.getElem_mem _)
    have hez1_le_w : (cs.take (ez - 1)).sum ≤ (cs.take sz).sum + epochWidthC c n t_s L₀ ξ cs z := by
      by_cases hcase : ez - 1 = sz
      · rw [hcase]; omega
      · have := heb.2.2.1 (ez - 1) (by omega) (by omega)
        change L₀ + 2 + (cs.take (ez - 1)).sum ≤ L₀ + 2 + (cs.take sz).sum + epochWidthC c n t_s L₀ ξ cs z at this
        omega
    rw [he1_take, List.sum_append, List.sum_singleton]; omega
  have hIe_sum : ∑ i ∈ Ie, cs[i]! ≤ (∑ z ∈ Z, epochWidthC c n t_s L₀ ξ cs z) + Z.card * C_max :=
    ((Finset.sum_le_sum_of_subset hie_sub).trans (finset_sum_biUnion_le_nat Z _ _)).trans
      ((Finset.sum_le_sum hz_sum).trans_eq (by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]))
  have hI_split : ∑ i ∈ I, cs[i]! = ∑ i ∈ Iw, cs[i]! + ∑ i ∈ Ie, cs[i]! := by
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  have hZ_card : Z.card ≤ y - x := by dsimp [Z]; rw [Nat.card_Ioo]; omega
  have hle_total : (cs.take sy).sum - (cs.take ex).sum ≤
      (whiteCountC c n t_s L₀ ξ cs + (y - x)) * C_max + ∑ z ∈ Z, epochWidthC c n t_s L₀ ξ cs z := by
    nlinarith [hico_xy.2, hI_split, hIw_sum, hIe_sum, Nat.mul_le_mul_right C_max hZ_card]
  refine ⟨hwx_lt_sy, ?_⟩
  rw [show L₀ + 2 + (cs.take sy).sum - wx =
      (L₀ + 2 + (cs.take ex).sum - wx) + ((cs.take sy).sum - (cs.take ex).sum) by omega]
  calc (L₀ + 2 + (cs.take ex).sum - wx) + ((cs.take sy).sum - (cs.take ex).sum)
      ≤ C_max + ((whiteCountC c n t_s L₀ ξ cs + (y - x)) * C_max +
          ∑ z ∈ Z, epochWidthC c n t_s L₀ ξ cs z) := Nat.add_le_add h_exit_x hle_total
    _ = (1 + whiteCountC c n t_s L₀ ξ cs + (y - x)) * C_max +
          ∑ z ∈ Z, epochWidthC c n t_s L₀ ξ cs z := by ring

theorem epochGapC_spec {c : ℤ} {n t_s L₀ C_max : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ}
    (hC1 : 1 ≤ C_max) (htm : t_s + 2 * cs.length + 15 ≤ n) (hsmall : HasSmallJumps C_max cs)
    {x y : ℕ} (hxy : x < y) (hy : y < epochCountC c n t_s L₀ ξ cs) :
    L₀ + 2 + (cs.take (epochStartStepC c n t_s L₀ ξ cs y)).sum - epochWallC c n t_s L₀ ξ cs x ≤
        C_max * epochGapC c n t_s L₀ C_max ξ cs x y ∧
      epochGapC c n t_s L₀ C_max ξ cs x y ≤
        2 + whiteCountC c n t_s L₀ ξ cs + epochCountC c n t_s L₀ ξ cs +
          ∑ z ∈ Finset.Ioo x y, epochWidthC c n t_s L₀ ξ cs z := by
  have hgb := epoch_gap_step_sum_bound_c htm hsmall hxy hy
  set gap := L₀ + 2 + (cs.take (epochStartStepC c n t_s L₀ ξ cs y)).sum - epochWallC c n t_s L₀ ξ cs x
  have hlt_div : gap < (gap / C_max + 1) * C_max := by
    have h := Nat.lt_div_mul_add (a := gap) (by omega : 0 < C_max); ring_nf at h ⊢; omega
  have hle_div : (gap / C_max) * C_max ≤ gap := by
    have := Nat.div_mul_le_self gap C_max; omega
  have h_quot : gap / C_max ≤ 1 + whiteCountC c n t_s L₀ ξ cs + (y - x) +
      ∑ z ∈ Finset.Ioo x y, epochWidthC c n t_s L₀ ξ cs z := by
    set S := 1 + whiteCountC c n t_s L₀ ξ cs + (y - x)
    set W := ∑ z ∈ Finset.Ioo x y, epochWidthC c n t_s L₀ ξ cs z
    have hW_le : W ≤ W * C_max := Nat.le_mul_of_pos_right W hC1
    exact (Nat.mul_le_mul_right_iff hC1).mp (by
      calc (gap / C_max) * C_max ≤ gap := hle_div
        _ ≤ S * C_max + W := hgb.2
        _ ≤ S * C_max + W * C_max := by omega
        _ = (S + W) * C_max := by ring)
  refine ⟨by dsimp [epochGapC]; rw [mul_comm C_max]; exact hlt_div.le, ?_⟩
  have hsub_le : y - x ≤ epochCountC c n t_s L₀ ξ cs := by omega
  dsimp [epochGapC]
  exact (Nat.succ_le_succ h_quot).trans (by omega)

theorem stage_pigeonhole_good_pair_c {c : ℤ} (hc : c % 3 ≠ 0)
    {N t_s L₀ m_s k_s R_stage B_skip C_max S_log L₂ u_star : ℕ}
    {ξ : ZMod (3 ^ N)} (hξ : ¬ 3 ∣ ξ.val)
    {cs : List ℕ} (hlen : cs.length = m_s) (h2 : ∀ d ∈ cs, 2 ≤ d)
    (hkt : t_s + k_s = N) (hms_eq : m_s = (99 * k_s) / 200) (hk_big : 20000 ≤ k_s)
    (hC1 : 1 ≤ C_max) (hS1 : 1 ≤ S_log)
    (h_white : whiteCountC c N t_s L₀ ξ cs < R_stage)
    (h_tri : triangleExitCountC c N t_s L₀ ξ cs < 2 + 2 * R_stage + B_skip)
    (h_small : HasSmallJumps C_max cs) (h_sub : SubintervalGood L₂ m_s cs)
    (K_ep B : ℕ) (hKep_eq : K_ep = 4 + 4 * R_stage + B_skip)
    (hB_eq : B = 16 * K_ep * C_max * S_log) (hu_gt : 32 * K_ep < u_star ^ 2)
    (hm_thresh : K_ep * ((treeThresh B u_star) ^ 2 + 1) ≤ m_s / 200)
    (hdev_thresh : (Nat.sqrt m_s : ℝ) * (L₂ : ℝ) + ((C_max + 4) * L₂ ^ 3 : ℝ) ≤ (k_s : ℝ) / 100) :
    ∃ x y, x < y ∧ y < epochCountC c N t_s L₀ ξ cs ∧ epochCountC c N t_s L₀ ξ cs ≤ K_ep ∧
      AbstractLogGoodPair B C_max S_log (epochWidthC c N t_s L₀ ξ cs)
        (epochGapC c N t_s L₀ C_max ξ cs) x y := by
  have htm : t_s + 2 * cs.length + 15 ≤ N := by omega
  have hec_le := epochCountC_le_one_add_white_add_tri (L₀ := L₀) hc hξ cs htm
  have hec_le_K : epochCountC c N t_s L₀ ξ cs ≤ K_ep := by omega
  let W₀ : ℕ := treeThresh B u_star
  have hKm : K_ep * W₀ ^ 2 + K_ep ≤ m_s / 200 := by dsimp [W₀]; linarith [hm_thresh]
  let A_l : ℕ := m_s / 100
  have hcov_l := epoch_interval_covering_c (c := c) (L₀ := L₀) (ξ := ξ) htm (Nat.zero_le A_l) (by omega : A_l ≤ cs.length)
  let S_l := (Finset.range (epochCountC c N t_s L₀ ξ cs)).filter
    fun z => 0 < epochEndStepC c N t_s L₀ ξ cs z ∧ epochStartStepC c N t_s L₀ ξ cs z < A_l
  have hex_l : ∃ l ∈ S_l, W₀ ^ 2 ≤ epochWidthC c N t_s L₀ ξ cs l := by
    by_contra hnot; push Not at hnot
    have hsum_le : ∑ z ∈ S_l, (epochEndStepC c N t_s L₀ ξ cs z - epochStartStepC c N t_s L₀ ξ cs z) ≤
        S_l.card * W₀ ^ 2 :=
      ((Finset.sum_le_sum fun z hz => epoch_width_step_bound_c (c := c) (L₀ := L₀) (ξ := ξ) h2
        (Finset.mem_range.mp (Finset.mem_filter.mp hz).1)).trans
        (Finset.sum_le_sum fun z hz => Nat.succ_le_of_lt (hnot z hz))).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul])
    have hSl_card : S_l.card ≤ K_ep :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simpa using hec_le_K)
    have h2m := Nat.mul_le_mul_right (W₀ ^ 2) hSl_card
    dsimp only [A_l, S_l] at hcov_l hsum_le h2m; omega
  rcases hex_l with ⟨l, hl_mem, hdl⟩
  have hl_ec := Finset.mem_range.mp (Finset.mem_filter.mp hl_mem).1
  have hl_s_lt := (Finset.mem_filter.mp hl_mem).2.2
  have hdev_r : ∀ {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m_s),
      |(((cs.drop i).take (j - i)).sum : ℝ) - 4 * ((j - i : ℕ) : ℝ)| ≤ (k_s : ℝ) / 100 :=
    fun {i j} hij hj => by
      have hsq_le : (Nat.sqrt (j - i) : ℝ) ≤ (Nat.sqrt m_s : ℝ) := by
        exact_mod_cast Nat.sqrt_le_sqrt (by omega : j - i ≤ m_s)
      nlinarith [subinterval_dev_all h_small h_sub hij hj, Nat.cast_nonneg (α := ℝ) L₂]
  set sl := epochStartStepC c N t_s L₀ ξ cs l
  have hst_l := (epochStartStepC_spec hl_ec).2
  have hblk_l : isBlackC c N (N - (t_s + 2 * sl)) (L₀ + 2 + (cs.take sl).sum) ξ := by
    unfold isEpochStartAtC at hst_l; simp only [Bool.and_eq_true, decide_eq_true_eq] at hst_l
    have hsteps : (runEpochTrkC c N t_s L₀ ξ (cs.take sl)).steps = sl :=
      (runEpochTrkC_steps c N t_s L₀ ξ _).trans (List.length_take_of_le (epochStartStepC_spec hl_ec).1.le)
    have hcurL := runEpochTrkC_curL c N t_s L₀ ξ (cs.take sl)
    have hb := hst_l.1.2; rw [hsteps, hcurL] at hb; exact hb
  have h5dl := black_pointVal2C_five_lt_eight_k (by omega) (Nat.sub_le _ _) hc hξ hblk_l
  set j_r : ℕ := (99 * m_s) / 100
  have hwl_lt_jr : epochWallC c N t_s L₀ ξ cs l < L₀ + 2 + (cs.take j_r).sum := by
    have hdev_sl := hdev_r (Nat.zero_le sl) (by omega)
    have hdev_jr := hdev_r (Nat.zero_le j_r) (by omega)
    simp only [List.drop_zero, Nat.sub_zero] at hdev_sl hdev_jr
    have hsl_r : (sl : ℝ) ≤ (k_s : ℝ) / 200 := by
      have : (200 : ℝ) * (sl : ℝ) ≤ (k_s : ℝ) := by exact_mod_cast (by omega : 200 * sl ≤ k_s)
      linarith
    have hdl_r : (pointVal2C c N (N - (t_s + 2 * sl)) (L₀ + 2 + (cs.take sl).sum) ξ : ℝ) ≤
        (8 * (k_s : ℝ)) / 5 := by
      have : 5 * (pointVal2C c N (N - (t_s + 2 * sl)) (L₀ + 2 + (cs.take sl).sum) ξ : ℝ) ≤
          8 * (k_s : ℝ) := by exact_mod_cast (by omega : 5 * _ ≤ 8 * k_s)
      linarith
    have hjr_r : 1.94 * (k_s : ℝ) ≤ 4 * (j_r : ℝ) := by
      have : 194 * (k_s : ℝ) ≤ 400 * (j_r : ℝ) := by exact_mod_cast (by omega : 194 * k_s ≤ 400 * j_r)
      linarith
    have hlt_r : ((cs.take sl).sum : ℝ) +
        (pointVal2C c N (N - (t_s + 2 * sl)) (L₀ + 2 + (cs.take sl).sum) ξ : ℝ) <
        ((cs.take j_r).sum : ℝ) := by
      linarith [(abs_le.mp hdev_sl).2, (abs_le.mp hdev_jr).1,
        show (0 : ℝ) < k_s from Nat.cast_pos.mpr (by omega)]
    have hlt_nat : (cs.take sl).sum + pointVal2C c N (N - (t_s + 2 * sl)) (L₀ + 2 + (cs.take sl).sum) ξ <
        (cs.take j_r).sum := by exact_mod_cast hlt_r
    change L₀ + 2 + (cs.take sl).sum +
        pointVal2C c N (N - (t_s + 2 * sl)) (L₀ + 2 + (cs.take sl).sum) ξ <
        L₀ + 2 + (cs.take j_r).sum
    omega
  have hel_le_jr : epochEndStepC c N t_s L₀ ξ cs l ≤ j_r := by
    unfold epochEndStepC; dsimp only
    set E := (Finset.range (cs.length + 1)).filter fun j =>
      sl < j ∧ (epochWallC c N t_s L₀ ξ cs l < L₀ + 2 + (cs.take j).sum ∨ j = cs.length)
    have hjr_mem : j_r ∈ E := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by dsimp [j_r, A_l] at hl_s_lt ⊢; omega, Or.inl hwl_lt_jr⟩
    have hne : E.Nonempty := ⟨j_r, hjr_mem⟩
    simp only [hne, ↓reduceDIte]; exact Finset.min'_le E j_r hjr_mem
  have hcov_r := epoch_interval_covering_c (c := c) (L₀ := L₀) (ξ := ξ) htm
    (by have := (epochEndStepC_bounds hl_ec).2.1; omega : epochEndStepC c N t_s L₀ ξ cs l ≤ cs.length)
    (le_refl cs.length)
  let S_r := (Finset.range (epochCountC c N t_s L₀ ξ cs)).filter
    fun z => epochEndStepC c N t_s L₀ ξ cs l < epochEndStepC c N t_s L₀ ξ cs z ∧
      epochStartStepC c N t_s L₀ ξ cs z < cs.length
  have hex_r : ∃ r ∈ S_r, W₀ ≤ epochWidthC c N t_s L₀ ξ cs r := by
    by_contra hnot; push Not at hnot
    have hsum_le : ∑ z ∈ S_r, (epochEndStepC c N t_s L₀ ξ cs z - epochStartStepC c N t_s L₀ ξ cs z) ≤
        S_r.card * W₀ :=
      ((Finset.sum_le_sum fun z hz => epoch_width_step_bound_c (c := c) (L₀ := L₀) (ξ := ξ) h2
        (Finset.mem_range.mp (Finset.mem_filter.mp hz).1)).trans
        (Finset.sum_le_sum fun z hz => Nat.succ_le_of_lt (hnot z hz))).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul])
    have hSr_card : S_r.card ≤ K_ep :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simpa using hec_le_K)
    have h2m := Nat.mul_le_mul hSr_card (Nat.le_self_pow (by decide : 2 ≠ 0) W₀)
    dsimp only [S_r] at hcov_r hsum_le h2m; dsimp only [j_r] at hel_le_jr; omega
  rcases hex_r with ⟨r, hr_mem, hdr⟩
  have hr_ec := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1
  have hel_lt_er := (Finset.mem_filter.mp hr_mem).2.1
  have hl_lt_r : l < r := by
    by_contra hnot
    rcases eq_or_lt_of_le (Nat.not_lt.mp hnot) with rfl | hrl
    · exact Nat.lt_irrefl _ hel_lt_er
    · have := epoch_order_c hrl hl_ec; have := (epochEndStepC_bounds hl_ec).1; omega
  have hKgap_eq : B = 8 * (2 * K_ep) * C_max * S_log := by rw [hB_eq]; ring
  have hG_bd : ∀ a b, a < b → b ≤ epochCountC c N t_s L₀ ξ cs - 1 →
      epochGapC c N t_s L₀ C_max ξ cs a b ≤
        2 * K_ep + ∑ j ∈ Finset.Ioo a b, epochWidthC c N t_s L₀ ξ cs j := fun a b hab hb => by
    have hsp := epochGapC_spec (c := c) (L₀ := L₀) (ξ := ξ) hC1 htm h_small hab (by omega)
    omega
  dsimp only [W₀] at hdl hdr; rw [hKgap_eq] at hdl hdr ⊢
  rcases abstract_good_pair_exists (2 * K_ep) C_max S_log (by omega) hC1 hS1
    (epochWidthC c N t_s L₀ ξ cs) (epochGapC c N t_s L₀ C_max ξ cs)
    (epochCountC c N t_s L₀ ξ cs - 1) u_star (by omega) hG_bd
    (by omega : 16 * (2 * K_ep) < u_star ^ 2) l r hl_lt_r (by omega) hdl hdr with
    ⟨x, y, _, hxy, hy_le, hgood⟩
  exact ⟨x, y, hxy, by omega, hec_le_K, hgood⟩

end
end PostTaoBridge.OddCSection7StagePigeonholeBase

/- APAF Bioinformatics | OddCSection7StagePigeonholeBase.lean | Approved | 2026-12-26 -/
