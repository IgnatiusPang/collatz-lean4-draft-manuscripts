/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzLean.SyracuseCore
import CollatzAnalytic.SyracuseCharCore
import CollatzAnalytic.SyracuseValuationCylinders
import CollatzAnalytic.SyracuseGeomExpectation
import CollatzAnalytic.Section7TriangleGeometry
import CollatzAnalytic.Section6ZModFourier
import CollatzSynthesis.DensityAndOrbitMin
import CollatzSynthesis.LogAveragingPassOpt
import CollatzSynthesis.LogAveragingOddShells
import CollatzSynthesis.FirstPassageBijection
import CollatzSynthesis.FirstPassageStabParams
import CollatzSynthesis.FirstPassageShellBadTail
import CollatzSynthesis.FirstPassageNoneTail
import CollatzSynthesis.FirstPassageCoarseCoupling
import CollatzSynthesis.FirstPassageBadTrajBound
import CollatzSynthesis.FirstPassageInteriorSteps
import CollatzSynthesis.FirstPassageTrajGoodBackward
import CollatzSynthesis.FirstPassageFineOscillation

/-!
# `CollatzSynthesis.FirstPassageFineOscillationTail`
-/

namespace CollatzSynthesis

open scoped BigOperators
open Filter CollatzLean CollatzAnalytic
noncomputable section
open Classical

theorem fineTupleTail_sum_le {L m' : ℕ} (hL : 2 ^ 32 ≤ L)
    (hm_lo : 1 ≤ m') (hm_hi : m' ≤ tM_max L) :
    have := neZero_three_pow m'
    (∀ w : ZMod (3 ^ m'),
      0 ≤ syracIterDist m' m' w -
        ∑ l₂ ∈ (boundedLists m' (tK_sum L)).filter
          (fun l₂ => FineTupleGood L m' l₂ ∧ syracIterOffset (halfMod3Pow m') l₂ = w),
          (1 / 2 : ℝ) ^ l₂.sum) ∧
    (∑ w : ZMod (3 ^ m'),
      (syracIterDist m' m' w -
        ∑ l₂ ∈ (boundedLists m' (tK_sum L)).filter
          (fun l₂ => FineTupleGood L m' l₂ ∧ syracIterOffset (halfMod3Pow m') l₂ = w),
          (1 / 2 : ℝ) ^ l₂.sum)) ≤
      2 * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L) := by
  have : NeZero (3 ^ m') := neZero_three_pow m'
  let K := tK_sum L
  let S_fg := (boundedLists m' K).filter (fun l₂ => FineTupleGood L m' l₂)
  have hnonneg : ∀ w : ZMod (3 ^ m'),
      0 ≤ syracIterDist m' m' w -
        ∑ l₂ ∈ (boundedLists m' K).filter
          (fun l₂ => FineTupleGood L m' l₂ ∧ syracIterOffset (halfMod3Pow m') l₂ = w),
          (1 / 2 : ℝ) ^ l₂.sum := by
    intro w
    let G₁ : List ℕ → ℝ := fun l =>
      if FineTupleGood L m' l ∧ syracIterOffset (halfMod3Pow m') l = w then 1 else 0
    let G₂ : List ℕ → ℝ := fun l =>
      if syracIterOffset (halfMod3Pow m') l = w then 1 else 0
    have hsum1 :
        ∑ l₂ ∈ (boundedLists m' K).filter
          (fun l₂ => FineTupleGood L m' l₂ ∧ syracIterOffset (halfMod3Pow m') l₂ = w),
          (1 / 2 : ℝ) ^ l₂.sum =
          ∑ l₂ ∈ boundedLists m' K, (1 / 2 : ℝ) ^ l₂.sum * G₁ l₂ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l₂ _ => ?_
      dsimp [G₁]; split_ifs <;> ring
    have h12 : ∑ l₂ ∈ boundedLists m' K, (1 / 2 : ℝ) ^ l₂.sum * G₁ l₂ ≤
        ∑ l₂ ∈ boundedLists m' K, (1 / 2 : ℝ) ^ l₂.sum * G₂ l₂ := by
      refine Finset.sum_le_sum fun l₂ _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
      dsimp [G₁, G₂]
      split_ifs with h1 h2
      · norm_num
      · exact absurd h1.2 h2
      · norm_num
      · norm_num
    have h2dist := sum_boundedLists_le_geomRealTupleExpect m' K G₂
      (fun _ _ _ => ⟨by dsimp [G₂]; split_ifs <;> norm_num, by dsimp [G₂]; split_ifs <;> norm_num⟩)
    change _ ≤ syracIterDist m' m' w at h2dist
    linarith [hsum1, h12, h2dist]
  refine ⟨hnonneg, ?_⟩
  have hsum_part :
      (∑ w : ZMod (3 ^ m'), ∑ l₂ ∈ (boundedLists m' K).filter
          (fun l₂ => FineTupleGood L m' l₂ ∧ syracIterOffset (halfMod3Pow m') l₂ = w),
          (1 / 2 : ℝ) ^ l₂.sum) =
        ∑ l₂ ∈ S_fg, (1 / 2 : ℝ) ^ l₂.sum := by
    have hrew : ∀ w : ZMod (3 ^ m'),
        ∑ l₂ ∈ (boundedLists m' K).filter
          (fun l₂ => FineTupleGood L m' l₂ ∧ syracIterOffset (halfMod3Pow m') l₂ = w),
          (1 / 2 : ℝ) ^ l₂.sum =
          ∑ l₂ ∈ S_fg, if syracIterOffset (halfMod3Pow m') l₂ = w then (1 / 2 : ℝ) ^ l₂.sum else 0 := by
      intro w
      rw [Finset.sum_filter]
      dsimp [S_fg]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l₂ _ => ?_
      by_cases h1 : FineTupleGood L m' l₂ <;> by_cases h2 : syracIterOffset (halfMod3Pow m') l₂ = w <;> simp [h1, h2]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l₂ _ => ?_
    rw [Finset.sum_ite_eq Finset.univ (syracIterOffset (halfMod3Pow m') l₂)]
    simp
  have h1_eq : ∑ w : ZMod (3 ^ m'), syracIterDist m' m' w = 1 := syracIterDist_sum_eq_one m' m'
  rw [Finset.sum_sub_distrib, h1_eq, hsum_part]
  have hfg_bd := geomRealTupleExpect_fineTupleBad_le hL hm_lo hm_hi
  have hfg_sum_1 : geomRealTupleExpect m' (fun l => if FineTupleGood L m' l then (1 : ℝ) else 0) +
      geomRealTupleExpect m' (fun l => if ¬ FineTupleGood L m' l then (1 : ℝ) else 0) = 1 := by
    rw [← geomRealTupleExpect_add_of_bd m' 1 (by norm_num)
      (fun l => if FineTupleGood L m' l then 1 else 0)
      (fun l => if ¬ FineTupleGood L m' l then 1 else 0)
      (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
      (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)]
    have hfn : (fun l => (if FineTupleGood L m' l then (1 : ℝ) else 0) +
        (if ¬ FineTupleGood L m' l then 1 else 0)) = fun _ => 1 := by
      funext l; by_cases h : FineTupleGood L m' l <;> simp [h]
    rw [hfn, geomRealTupleExpect_const_one]
  have habs := abs_geomRealTupleExpect_sub_boundedLists m' K
    (fun l => if FineTupleGood L m' l then 1 else 0)
    (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
  have hbl_eq : ∑ l ∈ boundedLists m' K, (1 / 2 : ℝ) ^ l.sum * (if FineTupleGood L m' l then 1 else 0) =
      ∑ l ∈ S_fg, (1 / 2 : ℝ) ^ l.sum := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
  rw [hbl_eq] at habs
  have htail_m : (m' : ℝ) * (1 / 2 : ℝ) ^ K ≤ ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L) := by
    have hM_le_L : tM_max L ≤ L := by dsimp [tM_max]; have := Nat.mul_div_le L 33; omega
    have hm_le_L : (m' : ℝ) ≤ (L : ℝ) + 2 := by
      exact_mod_cast (by omega : m' ≤ L + 2)
    have h32_le_K : 32 * tt_log L ≤ K := by
      have h1m := million_mul_tt_log_le hL
      have hM_ge : 10 * L ≤ 33 * tM_max L + 320 := by
        dsimp [tM_max]; have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L); omega
      dsimp [K, tK_sum]; omega
    have hpow : (1 / 2 : ℝ) ^ K ≤ (1 / 2 : ℝ) ^ (32 * tt_log L) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h32_le_K
    exact mul_le_mul hm_le_L hpow (by positivity) (by positivity)
  have hsub_le : geomRealTupleExpect m' (fun l => if FineTupleGood L m' l then (1 : ℝ) else 0) -
      ∑ l ∈ S_fg, (1 / 2 : ℝ) ^ l.sum ≤ (m' : ℝ) * (1 / 2 : ℝ) ^ K := (abs_le.mp habs).2
  linarith

theorem sum_interiorFineLists_eq (B m' z_mid : ℕ) :
    ∑ l₂ ∈ InteriorFineLists B m' z_mid, (1 / 2 : ℝ) ^ l₂.sum =
      ∑ l₂ ∈ (boundedLists m' (tK_sum (Nat.log 2 B))).filter
        (fun l₂ => FineTupleGood (Nat.log 2 B) m' l₂ ∧
          (have := neZero_three_pow m';
            syracIterOffset (halfMod3Pow m') l₂ = ((z_mid : ℕ) : ZMod (3 ^ m')))),
        (1 / 2 : ℝ) ^ l₂.sum := by
  unfold InteriorFineLists
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l₂ _ => ?_
  by_cases h1 : FineTupleGood (Nat.log 2 B) m' l₂ <;>
    by_cases h2 : (have := neZero_three_pow m';
      syracIterOffset (halfMod3Pow m') l₂ = ((z_mid : ℕ) : ZMod (3 ^ m'))) <;>
    simp [h1, h2, eq_comm]

open Classical in
def sumCoarseT_int (B a b L z : ℕ) : ℝ :=
  ∑ l₁ ∈ GoodCoarseFinset B z, ∑ m' ∈ InteriorSteps a b (zMidOf L z l₁) L,
    ∑ l₂ ∈ InteriorFineLists B m' (zMidOf L z l₁), (nBackOf (zMidOf L z l₁) m' l₂ : ℝ)⁻¹

open Classical in
def sumCoarseT_geom (B a b L z : ℕ) : ℝ :=
  ∑ l₁ ∈ GoodCoarseFinset B z, ∑ m' ∈ InteriorSteps a b (zMidOf L z l₁) L,
    ∑ l₂ ∈ InteriorFineLists B m' (zMidOf L z l₁),
      ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum

open Classical in
def sumCoarseT_dist (B a b L z : ℕ) : ℝ :=
  ∑ l₁ ∈ GoodCoarseFinset B z, ∑ m' ∈ InteriorSteps a b (zMidOf L z l₁) L,
    ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) *
      (have := neZero_three_pow m'; syracIterDist m' m' ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')))

open Classical in
def sumCoarseT_osc (B a b L k_c z : ℕ) : ℝ :=
  ∑ l₁ ∈ GoodCoarseFinset B z, ∑ m' ∈ InteriorSteps a b (zMidOf L z l₁) L,
    (have := neZero_three_pow k_c; syracIterDist k_c k_c ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ k_c))) *
      ((3 : ℝ) ^ k_c / (zMidOf L z l₁ : ℝ))

open Classical in
def sumCoarseT_card (B a b z : ℕ) : ℝ :=
  (Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3)) * K_coarse B z

open Classical in
theorem sumCoarse_step1_le {x Y : ℝ}
    (hx : X₀_stab ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    let B : ℕ := ⌊x⌋₊
    let L : ℕ := Nat.log 2 B
    let a : ℕ := ⌈Y⌉₊
    let b : ℕ := ⌈Y ^ α_stab⌉₊
    ∑ z ∈ Finset.Icc 0 B,
      |passDist B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) -
        sumCoarseT_int B a b L z / oddShellWeight Y α_stab| ≤
      (25 + 160000) * (Real.log x) ^ (-c_stab) := by
  intro B L a b
  have hf := two_pow_32_shell_facts hx hY_lo hY_hi
  dsimp only at hf
  have hL : 2 ^ 32 ≤ L := hf.1
  have hY2 : 2 ≤ Y := hf.2.2.1
  have hgap : a + 4 ≤ b := hf.2.2.2.1
  have ha_ge1 : 1 ≤ a := by
    have : (2 : ℝ) ≤ (a : ℝ) := le_trans hY2 (Nat.le_ceil Y)
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (a : ℝ))
  have hw_pos : 0 < oddShellWeight Y α_stab := oddShellWeight_pos hY2 (by omega)
  have hshell_w := oddShellWeight_shell_ge hx hY_lo hY_hi
  dsimp only at hshell_w
  have hw_ge_L400 : (1 / 400 : ℝ) * (L : ℝ) ≤ oddShellWeight Y α_stab := hshell_w.1
  have hpass_num : ∀ z : ℕ,
      passDist B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) =
        (∑ n ∈ (oddShell Y α_stab).filter (fun n => passOpt B n = some z), (n : ℝ)⁻¹) /
          oddShellWeight Y α_stab := by
    intro z; unfold passDist oddShellPMF; rw [Finset.sum_filter, Finset.sum_div]
    refine Finset.sum_congr rfl fun n hn => by simp only [hn, ↓reduceIte]; split_ifs <;> ring
  have hsh := shell_hit_sub_interiorTriples_le hx hY_lo hY_hi
  dsimp only at hsh
  have hbad_t := oddShell_bad_traj_le hx hY_lo hY_hi
  dsimp only at hbad_t
  have hstrip_b := boundary_strips_weight_le (W := 2 * tDelta_S L + 1) ha_ge1 hgap
  have hdiv_strip :
      (∑ n ∈ (Finset.Ico a b).filter
          (fun n => n % 2 = 1 ∧ (n < 2 ^ (2 * tDelta_S L + 1) * a ∨ b ≤ 2 ^ (2 * tDelta_S L + 1) * n)),
          (n : ℝ)⁻¹) / oddShellWeight Y α_stab ≤ 160000 * (Real.log x) ^ (-c_stab) := by
    have htt_sq := tt_log_mul_tq_sqrt_div_le hx
    dsimp only at htt_sq
    have hnum_bd : (2 * ((2 * tDelta_S L + 1 : ℕ) : ℝ) + 5) ≤ 32 * ((tt_log L : ℝ) * (tq_sqrt L : ℝ)) + 7 := by
      dsimp [tDelta_S]; push_cast; linarith
    have hlogx_neg_nn : 0 ≤ (Real.log x) ^ (-c_stab) :=
      Real.rpow_nonneg (Real.log_pos (by
        have h4 : (4 : ℝ) ≤ X₀_stab := by
          dsimp [X₀_stab]
          calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
            _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        linarith)).le _
    have htt_ge1 : (1 : ℝ) ≤ (tt_log L : ℝ) * (tq_sqrt L : ℝ) := by
      have htt := tt_log_ge_34 hL
      have hsq : 1 ≤ tq_sqrt L := by dsimp [tq_sqrt]; exact Nat.le_sqrt.mpr (by omega)
      exact_mod_cast (by nlinarith : 1 ≤ tt_log L * tq_sqrt L)
    calc (∑ n ∈ (Finset.Ico a b).filter _, (n : ℝ)⁻¹) / oddShellWeight Y α_stab
        ≤ (2 * ((2 * tDelta_S L + 1 : ℕ) : ℝ) + 5) / oddShellWeight Y α_stab :=
          div_le_div_of_nonneg_right hstrip_b hw_pos.le
      _ ≤ (39 * ((tt_log L : ℝ) * (tq_sqrt L : ℝ))) / ((1 / 400 : ℝ) * (L : ℝ)) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hw_ge_L400
      _ = 15600 * (((tt_log L : ℝ) * (tq_sqrt L : ℝ)) / (L : ℝ)) := by ring
      _ ≤ 15600 * (2 * (Real.log x) ^ (-c_stab)) := mul_le_mul_of_nonneg_left htt_sq (by norm_num)
      _ ≤ 160000 * (Real.log x) ^ (-c_stab) := by linarith
  have heq_rw : ∑ z ∈ Finset.Icc 0 B,
      |passDist B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) -
        sumCoarseT_int B a b L z / oddShellWeight Y α_stab| =
      (∑ z ∈ Finset.Icc 0 B,
        |∑ n ∈ (oddShell Y α_stab).filter (fun n => passOpt B n = some z), (n : ℝ)⁻¹ -
          ∑ n ∈ (InteriorTriples B a b z).image (fun p => nBackOf (zMidOf L z p.1) p.2.1 p.2.2), (n : ℝ)⁻¹|) /
        oddShellWeight Y α_stab := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold sumCoarseT_int
    rw [hpass_num z, ← sum_interiorTriples_eq_image hx hY_lo hY_hi z, ← sub_div, abs_div, abs_of_pos hw_pos]
  rw [heq_rw]
  have hdiv_sh := div_le_div_of_nonneg_right hsh.2 hw_pos.le
  rw [add_div] at hdiv_sh
  exact le_trans hdiv_sh (by linarith [hbad_t, hdiv_strip])

open Classical in
theorem sumCoarse_step2_le {x Y : ℝ}
    (hx : X₀_stab ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    let B : ℕ := ⌊x⌋₊
    let L : ℕ := Nat.log 2 B
    let a : ℕ := ⌈Y⌉₊
    let b : ℕ := ⌈Y ^ α_stab⌉₊
    ∑ z ∈ Finset.Icc 0 B,
      |sumCoarseT_int B a b L z / oddShellWeight Y α_stab -
        sumCoarseT_geom B a b L z / oddShellWeight Y α_stab| ≤
      (Real.log x) ^ (-c_stab) := by
  intro B L a b
  have hf := two_pow_32_shell_facts hx hY_lo hY_hi
  dsimp only at hf
  have hL : 2 ^ 32 ≤ L := hf.1
  have hY2 : 2 ≤ Y := hf.2.2.1
  have hgap : a + 4 ≤ b := hf.2.2.2.1
  have hw_pos : 0 < oddShellWeight Y α_stab := oddShellWeight_pos hY2 (by omega)
  have hL_r_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhp : (1 / 2 : ℝ) ^ tt_log L ≤ (L : ℝ)⁻¹ :=
    le_trans (half_pow_tt_log_le L) (by rw [← one_div]; exact one_div_le_one_div_of_le hL_r_pos (by linarith))
  have htt_ge := tt_log_ge_34 hL
  have h1_le_logx_inv : (1 / 2 : ℝ) ^ (2 * tt_log L) ≤ (Real.log x) ^ (-c_stab) := by
    calc (1 / 2 : ℝ) ^ (2 * tt_log L) = (1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ tt_log L := by rw [two_mul, pow_add]
      _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ tt_log L := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ tt_log L)) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (L : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hhp (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (2 * (Real.log x) ^ (-c_stab)) := mul_le_mul_of_nonneg_left (inv_L_le_log_pow_neg hx) (by norm_num)
      _ = (Real.log x) ^ (-c_stab) := by ring
  have hterm_le : ∀ z ∈ Finset.Icc 0 B,
      |sumCoarseT_int B a b L z - sumCoarseT_geom B a b L z| ≤
        (1 / 2 : ℝ) ^ (90 * tt_log L) * sumCoarseT_int B a b L z := by
    intro z _
    have hsub_ge : 0 ≤ sumCoarseT_int B a b L z - sumCoarseT_geom B a b L z := by
      unfold sumCoarseT_int sumCoarseT_geom
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun l₁ hl₁ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun m' hm' => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun l₂ hl₂ => ?_
      have hcv := (mem_goodCoarseFinset_iff.mp hl₁).2
      have hfl := mem_interiorFineLists_iff.mp hl₂
      exact (interior_pair_forward hx hY_lo hY_hi hcv hm' hfl.2.1 hfl.2.2).2.2.2.2.2.1
    rw [abs_of_nonneg hsub_ge]
    unfold sumCoarseT_int sumCoarseT_geom
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun l₁ hl₁ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun m' hm' => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun l₂ hl₂ => ?_
    have hcv := (mem_goodCoarseFinset_iff.mp hl₁).2
    have hfl := mem_interiorFineLists_iff.mp hl₂
    exact (interior_pair_forward hx hY_lo hY_hi hcv hm' hfl.2.1 hfl.2.2).2.2.2.2.2.2
  have hsum_Tint : ∑ z ∈ Finset.Icc 0 B, sumCoarseT_int B a b L z ≤ oddShellWeight Y α_stab := by
    have hsh := shell_hit_sub_interiorTriples_le hx hY_lo hY_hi
    dsimp only at hsh
    have h1 : ∑ z ∈ Finset.Icc 0 B, sumCoarseT_int B a b L z ≤
        ∑ z ∈ Finset.Icc 0 B, ∑ n ∈ (oddShell Y α_stab).filter (fun n => passOpt B n = some z), (n : ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun z hz => ?_
      unfold sumCoarseT_int; rw [sum_interiorTriples_eq_image hx hY_lo hY_hi z]
      exact hsh.1 z hz
    have hdisj : (Finset.Icc 0 B : Set ℕ).PairwiseDisjoint
        (fun z => (oddShell Y α_stab).filter (fun n => passOpt B n = some z)) := by
      intro z₁ _ z₂ _ hne
      refine Finset.disjoint_left.mpr fun n hn₁ hn₂ => ?_
      have hp1 := (Finset.mem_filter.mp hn₁).2
      have hp2 := (Finset.mem_filter.mp hn₂).2
      rw [hp1] at hp2; exact hne (Option.some.inj hp2)
    have h2 : ∑ z ∈ Finset.Icc 0 B, ∑ n ∈ (oddShell Y α_stab).filter (fun n => passOpt B n = some z), (n : ℝ)⁻¹ ≤
        oddShellWeight Y α_stab := by
      rw [← Finset.sum_biUnion hdisj]; unfold oddShellWeight
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    exact le_trans h1 h2
  have heq_div : ∑ z ∈ Finset.Icc 0 B,
      |sumCoarseT_int B a b L z / oddShellWeight Y α_stab -
        sumCoarseT_geom B a b L z / oddShellWeight Y α_stab| =
      (∑ z ∈ Finset.Icc 0 B, |sumCoarseT_int B a b L z - sumCoarseT_geom B a b L z|) / oddShellWeight Y α_stab := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun z _ => by rw [← sub_div, abs_div, abs_of_pos hw_pos]
  rw [heq_div]
  have hpow90 : (1 / 2 : ℝ) ^ (90 * tt_log L) ≤ (1 / 2 : ℝ) ^ (2 * tt_log L) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc (∑ z ∈ Finset.Icc 0 B, |sumCoarseT_int B a b L z - sumCoarseT_geom B a b L z|) / oddShellWeight Y α_stab
      ≤ ((1 / 2 : ℝ) ^ (90 * tt_log L) * ∑ z ∈ Finset.Icc 0 B, sumCoarseT_int B a b L z) / oddShellWeight Y α_stab := by
        refine div_le_div_of_nonneg_right ?_ hw_pos.le
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_le
    _ ≤ ((1 / 2 : ℝ) ^ (90 * tt_log L) * oddShellWeight Y α_stab) / oddShellWeight Y α_stab :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_Tint (by positivity)) hw_pos.le
    _ = (1 / 2 : ℝ) ^ (90 * tt_log L) := mul_div_cancel_right₀ _ hw_pos.ne'
    _ ≤ (1 / 2 : ℝ) ^ (2 * tt_log L) := hpow90
    _ ≤ (Real.log x) ^ (-c_stab) := h1_le_logx_inv

open Classical in
theorem sumCoarse_step3_le {x Y : ℝ}
    (hx : X₀_stab ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    let B : ℕ := ⌊x⌋₊
    let L : ℕ := Nat.log 2 B
    let a : ℕ := ⌈Y⌉₊
    let b : ℕ := ⌈Y ^ α_stab⌉₊
    ∑ z ∈ Finset.Icc 0 B,
      |sumCoarseT_geom B a b L z / oddShellWeight Y α_stab -
        sumCoarseT_dist B a b L z / oddShellWeight Y α_stab| ≤
      (Real.log x) ^ (-c_stab) := by
  intro B L a b
  set M : ℕ := tM_max L
  have hf := two_pow_32_shell_facts hx hY_lo hY_hi
  dsimp only at hf
  have hL : 2 ^ 32 ≤ L := hf.1
  have hY2 : 2 ≤ Y := hf.2.2.1
  have hgap : a + 4 ≤ b := hf.2.2.2.1
  have hw_pos : 0 < oddShellWeight Y α_stab := oddShellWeight_pos hY2 (by omega)
  have hshell_w := oddShellWeight_shell_ge hx hY_lo hY_hi
  dsimp only at hshell_w
  have hw_ge1 : 1 ≤ oddShellWeight Y α_stab := by
    have : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith [hshell_w.1]
  have hL_r_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhp : (1 / 2 : ℝ) ^ tt_log L ≤ (L : ℝ)⁻¹ :=
    le_trans (half_pow_tt_log_le L) (by rw [← one_div]; exact one_div_le_one_div_of_le hL_r_pos (by linarith))
  have htt_ge := tt_log_ge_34 hL
  have h1_le_logx_inv : (1 / 2 : ℝ) ^ (2 * tt_log L) ≤ (Real.log x) ^ (-c_stab) := by
    calc (1 / 2 : ℝ) ^ (2 * tt_log L) = (1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ tt_log L := by rw [two_mul, pow_add]
      _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ tt_log L := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ tt_log L)) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (L : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hhp (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (2 * (Real.log x) ^ (-c_stab)) := mul_le_mul_of_nonneg_left (inv_L_le_log_pow_neg hx) (by norm_num)
      _ = (Real.log x) ^ (-c_stab) := by ring
  have hM_le_L : M ≤ L := by dsimp [M, tM_max]; have := Nat.mul_div_le L 33; omega
  have htail_m : ∀ m' ∈ Finset.Icc 1 M,
      ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinset B z,
        ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) *
          ((have := neZero_three_pow m'; syracIterDist m' m' ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m'))) -
            ∑ l₂ ∈ InteriorFineLists B m' (zMidOf L z l₁), (1 / 2 : ℝ) ^ l₂.sum) ≤
        4 * ((L : ℝ) + 2) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ (32 * tt_log L) := by
    intro m' hm'
    rcases Finset.mem_Icc.mp hm' with ⟨hm_lo, hm_hi⟩
    have ft := fineTupleTail_sum_le hL hm_lo hm_hi
    have hrew_if : ∀ z l₁,
        ∑ l₂ ∈ InteriorFineLists B m' (zMidOf L z l₁), (1 / 2 : ℝ) ^ l₂.sum =
          ∑ l₂ ∈ (boundedLists m' (tK_sum L)).filter
            (fun l₂ => FineTupleGood L m' l₂ ∧
              (have := neZero_three_pow m'; syracIterOffset (halfMod3Pow m') l₂ = ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')))),
            (1 / 2 : ℝ) ^ l₂.sum := fun z l₁ => sum_interiorFineLists_eq B m' (zMidOf L z l₁)
    simp_rw [hrew_if]
    have hsz := sum_z_l1_zmid_error_le hL hm_lo hm_hi
      (fun w => (have := neZero_three_pow m'; syracIterDist m' m' w) -
        ∑ l₂ ∈ (boundedLists m' (tK_sum L)).filter
          (fun l₂ => FineTupleGood L m' l₂ ∧ syracIterOffset (halfMod3Pow m') l₂ = w),
          (1 / 2 : ℝ) ^ l₂.sum) ft.1
    dsimp only at hsz
    have hnonneg_c : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ tD_jump L := by positivity
    exact le_trans hsz ((mul_le_mul_of_nonneg_left ft.2 hnonneg_c).trans_eq (by ring))
  have hhp1 : (L : ℝ) * (1 / 2 : ℝ) ^ tt_log L ≤ 1 := by
    calc (L : ℝ) * (1 / 2 : ℝ) ^ tt_log L ≤ (L : ℝ) * (1 / (2 * ((L : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left (half_pow_tt_log_le L) (Nat.cast_nonneg _)
      _ ≤ (2 * ((L : ℝ) + 2)) * (1 / (2 * ((L : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 := by field_simp [(show (0 : ℝ) < 2 * ((L : ℝ) + 2) by positivity).ne']
  have hhp2 : ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ tt_log L ≤ 1 := by
    calc ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ tt_log L ≤ ((L : ℝ) + 2) * (1 / (2 * ((L : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left (half_pow_tt_log_le L) (by positivity)
      _ = 1 / 2 := by field_simp [(show (0 : ℝ) < (L : ℝ) + 2 by positivity).ne']
      _ ≤ 1 := by norm_num
  have hsub_ge : ∀ z ∈ Finset.Icc 0 B, 0 ≤ sumCoarseT_dist B a b L z - sumCoarseT_geom B a b L z := by
    intro z _
    unfold sumCoarseT_dist sumCoarseT_geom
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun l₁ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun m' hm' => ?_
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1 with ⟨hm_lo', hm_hi'⟩
    have hfl_eq : ∑ l₂ ∈ InteriorFineLists B m' (zMidOf L z l₁),
        ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum =
        ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) *
          ∑ l₂ ∈ (boundedLists m' (tK_sum L)).filter
            (fun l₂ => FineTupleGood L m' l₂ ∧
              (have := neZero_three_pow m'; syracIterOffset (halfMod3Pow m') l₂ = ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')))),
            (1 / 2 : ℝ) ^ l₂.sum := by
      rw [← Finset.mul_sum, sum_interiorFineLists_eq B m' (zMidOf L z l₁)]
    rw [hfl_eq, ← mul_sub]
    have hm_le_M' : m' ≤ tM_max L := le_trans hm_hi' (Nat.sub_le _ _)
    exact mul_nonneg (by positivity) ((fineTupleTail_sum_le hL (by omega) hm_le_M').1 _)
  have heq_div : ∑ z ∈ Finset.Icc 0 B,
      |sumCoarseT_geom B a b L z / oddShellWeight Y α_stab -
        sumCoarseT_dist B a b L z / oddShellWeight Y α_stab| =
      (∑ z ∈ Finset.Icc 0 B, (sumCoarseT_dist B a b L z - sumCoarseT_geom B a b L z)) / oddShellWeight Y α_stab := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun z hz => by
      rw [← sub_div, abs_div, abs_of_pos hw_pos, abs_sub_comm, abs_of_nonneg (hsub_ge z hz)]
  have hsum_le_Icc : ∑ z ∈ Finset.Icc 0 B, (sumCoarseT_dist B a b L z - sumCoarseT_geom B a b L z) ≤
      ∑ m' ∈ Finset.Icc 1 M, ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinset B z,
        ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) *
          ((have := neZero_three_pow m'; syracIterDist m' m' ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m'))) -
            ∑ l₂ ∈ InteriorFineLists B m' (zMidOf L z l₁), (1 / 2 : ℝ) ^ l₂.sum) := by
    have hterm_z : ∀ z ∈ Finset.Icc 0 B, sumCoarseT_dist B a b L z - sumCoarseT_geom B a b L z ≤
        ∑ l₁ ∈ GoodCoarseFinset B z, ∑ m' ∈ Finset.Icc 1 M,
          ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) *
            ((have := neZero_three_pow m'; syracIterDist m' m' ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m'))) -
              ∑ l₂ ∈ InteriorFineLists B m' (zMidOf L z l₁), (1 / 2 : ℝ) ^ l₂.sum) := by
      intro z _
      unfold sumCoarseT_dist sumCoarseT_geom
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun l₁ _ => ?_
      rw [← Finset.sum_sub_distrib]
      have hrew : ∀ m' : ℕ,
          ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) *
              (have := neZero_three_pow m'; syracIterDist m' m' ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m'))) -
            ∑ l₂ ∈ InteriorFineLists B m' (zMidOf L z l₁),
              ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum =
            ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) *
              ((have := neZero_three_pow m'; syracIterDist m' m' ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m'))) -
                ∑ l₂ ∈ InteriorFineLists B m' (zMidOf L z l₁), (1 / 2 : ℝ) ^ l₂.sum) := by
        intro m'; rw [← Finset.mul_sum, mul_sub]
      simp_rw [hrew]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _ |>.trans
        (Finset.Icc_subset_Icc (by omega) (Nat.sub_le _ _))) fun m' hm' _ => ?_
      rcases Finset.mem_Icc.mp hm' with ⟨hm1, hm2⟩
      refine mul_nonneg (by positivity) ?_
      rw [sum_interiorFineLists_eq B m' (zMidOf L z l₁)]
      exact (fineTupleTail_sum_le hL hm1 hm2).1 _
    calc ∑ z ∈ Finset.Icc 0 B, (sumCoarseT_dist B a b L z - sumCoarseT_geom B a b L z)
        ≤ ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinset B z, ∑ m' ∈ Finset.Icc 1 M, _ := Finset.sum_le_sum hterm_z
      _ = ∑ z ∈ Finset.Icc 0 B, ∑ m' ∈ Finset.Icc 1 M, ∑ l₁ ∈ GoodCoarseFinset B z, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ m' ∈ Finset.Icc 1 M, ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinset B z, _ := Finset.sum_comm
  have hpow_bd : (M : ℝ) * (4 * ((L : ℝ) + 2) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ (32 * tt_log L)) ≤
      (1 / 2 : ℝ) ^ (2 * tt_log L) := by
    have hcan : (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ (32 * tt_log L) = (1 / 2 : ℝ) ^ (12 * tt_log L) := by
      dsimp [tD_jump]
      rw [show 32 * tt_log L = 20 * tt_log L + 12 * tt_log L by omega, pow_add, ← mul_assoc,
        show (2 : ℝ) ^ (20 * tt_log L) * (1 / 2 : ℝ) ^ (20 * tt_log L) = 1 by rw [← mul_pow]; norm_num, one_mul]
    have hsplit : (1 / 2 : ℝ) ^ (12 * tt_log L) =
        (1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ (8 * tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by
      rw [show 12 * tt_log L = tt_log L + tt_log L + 8 * tt_log L + 2 * tt_log L by omega, pow_add, pow_add, pow_add]
    have h8 : 4 * (1 / 2 : ℝ) ^ (8 * tt_log L) ≤ 1 := by
      calc 4 * (1 / 2 : ℝ) ^ (8 * tt_log L) ≤ 4 * (1 / 2 : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num)
        _ = 1 := by norm_num
    have hM_le_r : (M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hM_le_L
    calc (M : ℝ) * (4 * ((L : ℝ) + 2) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ (32 * tt_log L))
        = 4 * ((M : ℝ) * ((L : ℝ) + 2)) * ((2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ (32 * tt_log L)) := by ring
      _ = 4 * ((M : ℝ) * ((L : ℝ) + 2)) *
            ((1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ (8 * tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L)) := by
          rw [hcan, hsplit]
      _ ≤ 4 * ((L : ℝ) * ((L : ℝ) + 2)) *
            ((1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ (8 * tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hM_le_r (by positivity)) (by norm_num)) (by positivity)
      _ = (((L : ℝ) * (1 / 2 : ℝ) ^ tt_log L) * (((L : ℝ) + 2) * (1 / 2 : ℝ) ^ tt_log L)) *
            (4 * (1 / 2 : ℝ) ^ (8 * tt_log L)) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by ring
      _ ≤ (1 * 1) * 1 * (1 / 2 : ℝ) ^ (2 * tt_log L) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hhp1 hhp2 (by positivity) (by positivity))
            h8 (by positivity) (by positivity)) (by positivity)
      _ = (1 / 2 : ℝ) ^ (2 * tt_log L) := by ring
  rw [heq_div]
  calc (∑ z ∈ Finset.Icc 0 B, (sumCoarseT_dist B a b L z - sumCoarseT_geom B a b L z)) / oddShellWeight Y α_stab
      ≤ (∑ m' ∈ Finset.Icc 1 M, 4 * ((L : ℝ) + 2) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ (32 * tt_log L)) /
          oddShellWeight Y α_stab :=
        div_le_div_of_nonneg_right (le_trans hsum_le_Icc (Finset.sum_le_sum htail_m)) hw_pos.le
    _ = ((M : ℝ) * (4 * ((L : ℝ) + 2) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ (32 * tt_log L))) /
          oddShellWeight Y α_stab := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    _ ≤ (1 / 2 : ℝ) ^ (2 * tt_log L) / oddShellWeight Y α_stab := div_le_div_of_nonneg_right hpow_bd hw_pos.le
    _ ≤ (1 / 2 : ℝ) ^ (2 * tt_log L) / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hw_ge1
    _ = (1 / 2 : ℝ) ^ (2 * tt_log L) := div_one _
    _ ≤ (Real.log x) ^ (-c_stab) := h1_le_logx_inv

end
end CollatzSynthesis

/- APAF Bioinformatics | FirstPassageFineOscillationTail.lean | Approved | 2026-12-07 -/
