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
import CollatzAnalytic.Section6FineScaleDecay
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
import CollatzSynthesis.FirstPassageFineOscillationTail

/-!
# `CollatzSynthesis.FirstPassageStabilizationMain`
-/

namespace CollatzSynthesis

open scoped BigOperators
open Filter CollatzLean CollatzAnalytic
noncomputable section

open Classical in
private theorem sumCoarse_step4_le {x Y C_osc : ℝ} (hC_osc_pos : 0 < C_osc)
    (hosc : ∀ k₀ k₁ m : ℕ, 1 ≤ k₀ → ∀ (hk01 : k₀ ≤ k₁), k₁ ≤ m →
      (have := neZero_three_pow k₁; have := neZero_three_pow k₀
       ∑ w : ZMod (3 ^ k₁),
         |syracIterDist m k₁ w - 1 / (3 : ℝ) ^ (k₁ - k₀) *
           syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w)| ≤
         C_osc * (k₀ : ℝ) ^ (-((40 : ℕ) : ℝ))))
    (hx : X₀_stab ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    let B : ℕ := ⌊x⌋₊
    let L : ℕ := Nat.log 2 B
    let k_c : ℕ := tk_coarse L
    let a : ℕ := ⌈Y⌉₊
    let b : ℕ := ⌈Y ^ α_stab⌉₊
    ∑ z ∈ Finset.Icc 0 B,
      |sumCoarseT_dist B a b L z / oddShellWeight Y α_stab -
        sumCoarseT_osc B a b L k_c z / oddShellWeight Y α_stab| ≤
      ((8 : ℝ) ^ 21 * (201 : ℝ) ^ 40 * C_osc * 2) * (Real.log x) ^ (-c_stab) := by
  intro B L k_c a b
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
  have hM_le_L : M ≤ L := by dsimp [M, tM_max]; have := Nat.mul_div_le L 33; omega
  have hk_pos : 1 ≤ k_c := by dsimp [k_c, tk_coarse]; omega
  have hk_lt_L : L ≤ 201 * k_c := by
    have h1 : L ≤ 200 * k_c + 199 := by
      dsimp [k_c, tk_coarse]; have := Nat.lt_div_mul_add (by decide : 0 < 200) (a := L); omega
    have h2 : 200 ≤ k_c := by dsimp [k_c, tk_coarse]; omega
    omega
  have h2tt_le : (2 : ℝ) ^ tt_log L ≤ 8 * (L : ℝ) := by
    have : 2 ^ Nat.log 2 (L + 2) ≤ L + 2 := Nat.pow_log_le_self 2 (by omega)
    have hnat_eq : 2 ^ tt_log L = 4 * 2 ^ Nat.log 2 (L + 2) := by
      dsimp [tt_log]; rw [pow_add]; ring
    have h1 : 2 ^ tt_log L ≤ 4 * (L + 2) := by omega
    have hL2 : 2 ≤ L := by omega
    exact_mod_cast le_trans h1 (by omega : 4 * (L + 2) ≤ 8 * L)
  have h2D_le : (2 : ℝ) ^ tD_jump L ≤ (8 : ℝ) ^ 20 * (L : ℝ) ^ 20 := by
    dsimp [tD_jump]
    rw [mul_comm 20, pow_mul]
    calc ((2 : ℝ) ^ tt_log L) ^ 20 ≤ (8 * (L : ℝ)) ^ 20 := pow_le_pow_left₀ (by positivity) h2tt_le 20
      _ = (8 : ℝ) ^ 20 * (L : ℝ) ^ 20 := mul_pow _ _ 20
  have herr_m : ∀ m' ∈ Finset.Icc (k_c + 1) M,
      ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinset B z,
        ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) *
          |(have := neZero_three_pow m'; syracIterDist m' m' ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m'))) -
            (1 / (3 : ℝ) ^ (m' - k_c)) *
              (have := neZero_three_pow k_c; syracIterDist k_c k_c ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ k_c)))| ≤
        2 * (2 : ℝ) ^ tD_jump L * (C_osc * (k_c : ℝ) ^ (-(40 : ℝ))) := by
    intro m' hm'
    rcases Finset.mem_Icc.mp hm' with ⟨hm_lo, hm_hi⟩
    have hmk : k_c ≤ m' := by omega
    have : NeZero (3 ^ m') := neZero_three_pow m'
    have : NeZero (3 ^ k_c) := neZero_three_pow k_c
    have hproj : ∀ u : ℕ, projMod3Pow m' k_c hmk (u : ZMod (3 ^ m')) = (u : ZMod (3 ^ k_c)) := fun u =>
      map_natCast (projMod3Pow m' k_c hmk) u
    have heq_osc : ∀ z l₁,
        |(have := neZero_three_pow m'; syracIterDist m' m' ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m'))) -
          (1 / (3 : ℝ) ^ (m' - k_c)) *
            (have := neZero_three_pow k_c; syracIterDist k_c k_c ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ k_c)))| =
          |(have := neZero_three_pow m'; syracIterDist m' m' ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m'))) -
            (1 / (3 : ℝ) ^ (m' - k_c)) *
              (have := neZero_three_pow k_c; syracIterDist m' k_c (projMod3Pow m' k_c hmk ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m'))))| := by
      intro z l₁; rw [hproj, syracIterDist_eq_of_le hmk]
    simp_rw [heq_osc]
    have hsz := sum_z_l1_zmid_error_le hL (by omega : 1 ≤ m') hm_hi
      (fun w => |syracIterDist m' m' w - (1 / (3 : ℝ) ^ (m' - k_c)) *
        syracIterDist m' k_c (projMod3Pow m' k_c hmk w)|) (fun _ => abs_nonneg _)
    dsimp only at hsz
    have hosc_bd := hosc k_c m' m' hk_pos hmk le_rfl
    dsimp only at hosc_bd
    push_cast at hosc_bd
    exact le_trans hsz (mul_le_mul_of_nonneg_left hosc_bd (by positivity))
  have htri_z : ∀ z ∈ Finset.Icc 0 B,
      |sumCoarseT_dist B a b L z - sumCoarseT_osc B a b L k_c z| ≤
        ∑ m' ∈ Finset.Icc (k_c + 1) M, ∑ l₁ ∈ GoodCoarseFinset B z,
          ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) *
            |(have := neZero_three_pow m'; syracIterDist m' m' ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m'))) -
              (1 / (3 : ℝ) ^ (m' - k_c)) *
                (have := neZero_three_pow k_c; syracIterDist k_c k_c ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ k_c)))| := by
    intro z _
    unfold sumCoarseT_dist sumCoarseT_osc
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ l₁ ∈ GoodCoarseFinset B z, _
        ≤ ∑ l₁ ∈ GoodCoarseFinset B z, ∑ m' ∈ InteriorSteps a b (zMidOf L z l₁) L,
            ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) *
              |(have := neZero_three_pow m'; syracIterDist m' m' ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m'))) -
                (1 / (3 : ℝ) ^ (m' - k_c)) *
                  (have := neZero_three_pow k_c; syracIterDist k_c k_c ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ k_c)))| := by
          refine Finset.sum_le_sum fun l₁ hl₁ => ?_
          rw [← Finset.sum_sub_distrib]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m' hm' => ?_)
          have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1
          have h3_split : (3 : ℝ) ^ m' = (3 : ℝ) ^ (m' - k_c) * (3 : ℝ) ^ k_c := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          have hcv := (mem_goodCoarseFinset_iff.mp hl₁).2
          have hzmid_pos : (0 : ℝ) < (zMidOf L z l₁ : ℝ) :=
            Nat.cast_pos.mpr (coarseValid_zMid_props hL hcv).1
          have heq_t : ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) *
                (have := neZero_three_pow m'; syracIterDist m' m' ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m'))) -
              (have := neZero_three_pow k_c; syracIterDist k_c k_c ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ k_c))) *
                ((3 : ℝ) ^ k_c / (zMidOf L z l₁ : ℝ)) =
              ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) *
                ((have := neZero_three_pow m'; syracIterDist m' m' ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m'))) -
                  (1 / (3 : ℝ) ^ (m' - k_c)) *
                    (have := neZero_three_pow k_c; syracIterDist k_c k_c ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ k_c)))) := by
            rw [h3_split]; field_simp [(by positivity : (3 : ℝ) ^ (m' - k_c) ≠ 0), hzmid_pos.ne']
          rw [heq_t, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ ∑ l₁ ∈ GoodCoarseFinset B z, ∑ m' ∈ Finset.Icc (k_c + 1) M, _ := by
          refine Finset.sum_le_sum fun l₁ _ =>
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _ |>.trans (Finset.Icc_subset_Icc le_rfl (Nat.sub_le _ _)))
              fun _ _ _ => by positivity
      _ = ∑ m' ∈ Finset.Icc (k_c + 1) M, ∑ l₁ ∈ GoodCoarseFinset B z, _ := Finset.sum_comm
  have hsum_z_bd : ∑ z ∈ Finset.Icc 0 B, |sumCoarseT_dist B a b L z - sumCoarseT_osc B a b L k_c z| ≤
      (M : ℝ) * (2 * (2 : ℝ) ^ tD_jump L * (C_osc * (k_c : ℝ) ^ (-(40 : ℝ)))) := by
    calc ∑ z ∈ Finset.Icc 0 B, |sumCoarseT_dist B a b L z - sumCoarseT_osc B a b L k_c z|
        ≤ ∑ z ∈ Finset.Icc 0 B, ∑ m' ∈ Finset.Icc (k_c + 1) M, _ := Finset.sum_le_sum htri_z
      _ = ∑ m' ∈ Finset.Icc (k_c + 1) M, ∑ z ∈ Finset.Icc 0 B, _ := Finset.sum_comm
      _ ≤ ∑ _m' ∈ Finset.Icc (k_c + 1) M, (2 * (2 : ℝ) ^ tD_jump L * (C_osc * (k_c : ℝ) ^ (-(40 : ℝ)))) :=
          Finset.sum_le_sum herr_m
      _ = (((Finset.Icc (k_c + 1) M).card : ℝ)) * (2 * (2 : ℝ) ^ tD_jump L * (C_osc * (k_c : ℝ) ^ (-(40 : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * (2 * (2 : ℝ) ^ tD_jump L * (C_osc * (k_c : ℝ) ^ (-(40 : ℝ)))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc (k_c + 1) M).card ≤ M)
  have hkc_pow40 : (k_c : ℝ) ^ (-(40 : ℝ)) ≤ (201 : ℝ) ^ 40 * (L : ℝ) ^ (-(40 : ℝ)) := by
    have hLk : (L : ℝ) / 201 ≤ (k_c : ℝ) := by
      have : (L : ℝ) ≤ 201 * (k_c : ℝ) := by exact_mod_cast hk_lt_L
      linarith
    calc (k_c : ℝ) ^ (-(40 : ℝ)) ≤ ((L : ℝ) / 201) ^ (-(40 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hLk (by norm_num)
      _ = (201 : ℝ) ^ (40 : ℝ) * (L : ℝ) ^ (-(40 : ℝ)) := by
          rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by norm_num),
            ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]
      _ = (201 : ℝ) ^ 40 * (L : ℝ) ^ (-(40 : ℝ)) := by rw [← Real.rpow_natCast (201 : ℝ) 40]; rfl
  have hL_alg : (M : ℝ) * (2 * (2 : ℝ) ^ tD_jump L * (C_osc * (k_c : ℝ) ^ (-(40 : ℝ)))) ≤
      (8 ^ 21 * (201 : ℝ) ^ 40 * C_osc) * (L : ℝ)⁻¹ := by
    have hM_r : (M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hM_le_L
    have hL20_40 : (L : ℝ) * ((L : ℝ) ^ 20 * (L : ℝ) ^ (-(40 : ℝ))) ≤ (L : ℝ)⁻¹ := by
      have h20 : (L : ℝ) ^ 20 = (L : ℝ) ^ (20 : ℝ) := (Real.rpow_natCast _ 20).symm
      have h1 : (L : ℝ) = (L : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      rw [h20]; conv_lhs => lhs; rw [h1]
      rw [← Real.rpow_add hL_r_pos, ← Real.rpow_add hL_r_pos, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ L)) (by norm_num)
    calc (M : ℝ) * (2 * (2 : ℝ) ^ tD_jump L * (C_osc * (k_c : ℝ) ^ (-(40 : ℝ))))
        ≤ (L : ℝ) * (2 * ((8 : ℝ) ^ 20 * (L : ℝ) ^ 20) * (C_osc * ((201 : ℝ) ^ 40 * (L : ℝ) ^ (-(40 : ℝ))))) :=
          mul_le_mul hM_r (mul_le_mul (mul_le_mul_of_nonneg_left h2D_le (by norm_num))
            (mul_le_mul_of_nonneg_left hkc_pow40 hC_osc_pos.le) (by positivity) (by positivity))
            (by positivity) hL_r_pos.le
      _ = (2 * (8 : ℝ) ^ 20 * (201 : ℝ) ^ 40 * C_osc) * ((L : ℝ) * ((L : ℝ) ^ 20 * (L : ℝ) ^ (-(40 : ℝ)))) := by ring
      _ ≤ (2 * (8 : ℝ) ^ 20 * (201 : ℝ) ^ 40 * C_osc) * (L : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hL20_40 (by positivity)
      _ ≤ ((8 : ℝ) ^ 21 * (201 : ℝ) ^ 40 * C_osc) * (L : ℝ)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hL_r_pos.le)
          have : 2 * (8 : ℝ) ^ 20 ≤ (8 : ℝ) ^ 21 := by rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 8) 20]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity)) hC_osc_pos.le
  have heq_div : ∑ z ∈ Finset.Icc 0 B,
      |sumCoarseT_dist B a b L z / oddShellWeight Y α_stab -
        sumCoarseT_osc B a b L k_c z / oddShellWeight Y α_stab| =
      (∑ z ∈ Finset.Icc 0 B, |sumCoarseT_dist B a b L z - sumCoarseT_osc B a b L k_c z|) / oddShellWeight Y α_stab := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun z _ => by rw [← sub_div, abs_div, abs_of_pos hw_pos]
  have hinvL := inv_L_le_log_pow_neg hx
  dsimp only at hinvL
  rw [heq_div]
  calc (∑ z ∈ Finset.Icc 0 B, |sumCoarseT_dist B a b L z - sumCoarseT_osc B a b L k_c z|) / oddShellWeight Y α_stab
      ≤ ((8 ^ 21 * (201 : ℝ) ^ 40 * C_osc) * (L : ℝ)⁻¹) / 1 :=
        div_le_div₀ (by positivity) (le_trans hsum_z_bd hL_alg) (by norm_num) hw_ge1
    _ = (8 ^ 21 * (201 : ℝ) ^ 40 * C_osc) * (L : ℝ)⁻¹ := div_one _
    _ ≤ (8 ^ 21 * (201 : ℝ) ^ 40 * C_osc) * (2 * (Real.log x) ^ (-c_stab)) :=
        mul_le_mul_of_nonneg_left hinvL (by positivity)
    _ = ((8 ^ 21 * (201 : ℝ) ^ 40 * C_osc) * 2) * (Real.log x) ^ (-c_stab) := by ring

open Classical in
private theorem sumCoarse_step5_le {x Y : ℝ}
    (hx : X₀_stab ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    let B : ℕ := ⌊x⌋₊
    let L : ℕ := Nat.log 2 B
    let k_c : ℕ := tk_coarse L
    let a : ℕ := ⌈Y⌉₊
    let b : ℕ := ⌈Y ^ α_stab⌉₊
    ∑ z ∈ Finset.Icc 0 B,
      |sumCoarseT_osc B a b L k_c z / oddShellWeight Y α_stab -
        sumCoarseT_card B a b z / oddShellWeight Y α_stab| ≤
      2000000000 * (Real.log x) ^ (-c_stab) := by
  intro B L k_c a b
  have hf := two_pow_32_shell_facts hx hY_lo hY_hi
  dsimp only at hf
  have hL : 2 ^ 32 ≤ L := hf.1
  have hY2 : 2 ≤ Y := hf.2.2.1
  have hw_pos : 0 < oddShellWeight Y α_stab := oddShellWeight_pos hY2 (by omega)
  have hshell_w := oddShellWeight_shell_ge hx hY_lo hY_hi
  dsimp only at hshell_w
  have hw_ge_L400 : (1 / 400 : ℝ) * (L : ℝ) ≤ oddShellWeight Y α_stab := hshell_w.1
  have hKc_sum : ∑ z ∈ Finset.Icc 0 B, K_coarse B z ≤ 50 * (tt_log L : ℝ) := sum_K_coarse_le hL
  have hterm : ∀ z ∈ Finset.Icc 0 B,
      |sumCoarseT_osc B a b L k_c z - sumCoarseT_card B a b z| ≤
        (6 * (tDelta_S L : ℝ) + 5) * K_coarse B z := by
    intro z _
    have heq_osc : sumCoarseT_osc B a b L k_c z = ∑ l₁ ∈ GoodCoarseFinset B z,
        ((InteriorSteps a b (zMidOf L z l₁) L).card : ℝ) *
          ((have := neZero_three_pow k_c; syracIterDist k_c k_c ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ k_c))) *
            ((3 : ℝ) ^ k_c / (zMidOf L z l₁ : ℝ))) := by
      unfold sumCoarseT_osc
      exact Finset.sum_congr rfl fun l₁ _ => by rw [Finset.sum_const, nsmul_eq_mul]
    have heq_card : sumCoarseT_card B a b z = ∑ l₁ ∈ GoodCoarseFinset B z,
        (Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3)) *
          ((have := neZero_three_pow k_c; syracIterDist k_c k_c ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ k_c))) *
            ((3 : ℝ) ^ k_c / (zMidOf L z l₁ : ℝ))) := by
      unfold sumCoarseT_card K_coarse; rw [Finset.mul_sum]
    rw [heq_osc, heq_card, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    rw [K_coarse, Finset.mul_sum]
    refine Finset.sum_le_sum fun l₁ hl₁ => ?_
    have hcv := (mem_goodCoarseFinset_iff.mp hl₁).2
    have hsd_nn : 0 ≤ (have := neZero_three_pow k_c; syracIterDist k_c k_c ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ k_c))) *
        ((3 : ℝ) ^ k_c / (zMidOf L z l₁ : ℝ)) := mul_nonneg (syracIterDist_nonneg _ _ _) (by positivity)
    rw [← sub_mul, abs_mul, abs_of_nonneg hsd_nn]
    exact mul_le_mul_of_nonneg_right (interiorSteps_card_approx hx hY_lo hY_hi hcv) hsd_nn
  have htt2 := tt_log_sq_mul_tq_sqrt_div_le hx
  dsimp only at htt2
  have hnum_bd : (6 * (tDelta_S L : ℝ) + 5) * (50 * (tt_log L : ℝ)) ≤ 3000 * ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) := by
    have htt := tt_log_ge_34 hL
    have hsq : 1 ≤ tq_sqrt L := by dsimp [tq_sqrt]; exact Nat.le_sqrt.mpr (by omega)
    exact_mod_cast (by dsimp [tDelta_S]; nlinarith only [htt, hsq] :
      (6 * tDelta_S L + 5) * (50 * tt_log L) ≤ 3000 * (tt_log L ^ 2 * tq_sqrt L))
  have heq_div : ∑ z ∈ Finset.Icc 0 B,
      |sumCoarseT_osc B a b L k_c z / oddShellWeight Y α_stab -
        sumCoarseT_card B a b z / oddShellWeight Y α_stab| =
      (∑ z ∈ Finset.Icc 0 B, |sumCoarseT_osc B a b L k_c z - sumCoarseT_card B a b z|) / oddShellWeight Y α_stab := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun z _ => by rw [← sub_div, abs_div, abs_of_pos hw_pos]
  rw [heq_div]
  have h4_x0 : (4 : ℝ) ≤ X₀_stab := by
    dsimp [X₀_stab]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hlogx_neg_nn : 0 ≤ (Real.log x) ^ (-c_stab) :=
    Real.rpow_nonneg (Real.log_pos (by linarith)).le _
  calc (∑ z ∈ Finset.Icc 0 B, |sumCoarseT_osc B a b L k_c z - sumCoarseT_card B a b z|) / oddShellWeight Y α_stab
      ≤ ((6 * (tDelta_S L : ℝ) + 5) * ∑ z ∈ Finset.Icc 0 B, K_coarse B z) / oddShellWeight Y α_stab := by
        refine div_le_div_of_nonneg_right ?_ hw_pos.le
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ ≤ ((6 * (tDelta_S L : ℝ) + 5) * (50 * (tt_log L : ℝ))) / ((1 / 400 : ℝ) * (L : ℝ)) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hKc_sum (by positivity)) (by positivity) hw_ge_L400
    _ ≤ (3000 * ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ))) / ((1 / 400 : ℝ) * (L : ℝ)) :=
        div_le_div_of_nonneg_right hnum_bd (by positivity)
    _ = 1200000 * (((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ)) := by ring
    _ ≤ 1200000 * (1024 * (Real.log x) ^ (-c_stab)) := mul_le_mul_of_nonneg_left htt2 (by norm_num)
    _ = 1228800000 * (Real.log x) ^ (-c_stab) := by ring
    _ ≤ 2000000000 * (Real.log x) ^ (-c_stab) := mul_le_mul_of_nonneg_right (by norm_num) hlogx_neg_nn

open Classical in
private theorem sumCoarse_step6_le {x Y : ℝ}
    (hx : X₀_stab ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    let B : ℕ := ⌊x⌋₊
    let a : ℕ := ⌈Y⌉₊
    let b : ℕ := ⌈Y ^ α_stab⌉₊
    ∑ z ∈ Finset.Icc 0 B,
      |sumCoarseT_card B a b z / oddShellWeight Y α_stab -
        (2 / Real.log (4 / 3)) * K_coarse B z| ≤
      1200000 * (Real.log x) ^ (-c_stab) := by
  intro B a b
  set L : ℕ := Nat.log 2 B
  have hf := two_pow_32_shell_facts hx hY_lo hY_hi
  dsimp only at hf
  have hL : 2 ^ 32 ≤ L := hf.1
  have hY2 : 2 ≤ Y := hf.2.2.1
  have hgap : a + 4 ≤ b := hf.2.2.2.1
  have hw_pos : 0 < oddShellWeight Y α_stab := oddShellWeight_pos hY2 (by omega)
  have hshell_w := oddShellWeight_shell_ge hx hY_lo hY_hi
  dsimp only at hshell_w
  have hw_ge_L400 : (1 / 400 : ℝ) * (L : ℝ) ≤ oddShellWeight Y α_stab := hshell_w.1
  have hL_r_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKc_sum : ∑ z ∈ Finset.Icc 0 B, K_coarse B z ≤ 50 * (tt_log L : ℝ) := sum_K_coarse_le hL
  have hc43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hc43_6 : (1 / 6 : ℝ) ≤ Real.log (4 / 3) := by
    have hl2 := half_le_log_two
    have hlog := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ (4 / 3 : ℝ) ^ 3 by norm_num)
    rw [Real.log_pow] at hlog; linarith
  have hwb := oddShellWeight_bounds hY2 (by norm_num [α_stab]) hgap
  have hY_pos : 0 < Y := by linarith
  have hYa_pos : 0 < Y ^ α_stab := Real.rpow_pos_of_pos hY_pos _
  have hba_diff : |Real.log ((b : ℝ) / (a : ℝ)) - 2 * oddShellWeight Y α_stab| ≤ 5 := by
    have ha_pos : (0 : ℝ) < (a : ℝ) := by have : Y ≤ (a : ℝ) := Nat.le_ceil Y; linarith
    have hb_pos : (0 : ℝ) < (b : ℝ) := by have : Y ^ α_stab ≤ (b : ℝ) := Nat.le_ceil _; linarith
    have ha_lt : (a : ℝ) < Y + 1 := Nat.ceil_lt_add_one hY_pos.le
    have hb_lt : (b : ℝ) < Y ^ α_stab + 1 := Nat.ceil_lt_add_one hYa_pos.le
    have hlog_eq : Real.log (Y ^ α_stab / Y) = (α_stab - 1) * Real.log Y := by
      rw [Real.log_div hYa_pos.ne' hY_pos.ne', Real.log_rpow hY_pos]; ring
    have hhi_log : Real.log ((b : ℝ) / (a : ℝ)) ≤ (α_stab - 1) * Real.log Y + 1 / Y := by
      have hba_le : (b : ℝ) / (a : ℝ) ≤ (Y ^ α_stab / Y) * (1 + 1 / Y ^ α_stab) := by
        have ha_ge : Y ≤ (a : ℝ) := Nat.le_ceil Y
        calc (b : ℝ) / (a : ℝ) ≤ (Y ^ α_stab + 1) / Y := div_le_div₀ (by positivity) hb_lt.le hY_pos ha_ge
          _ = (Y ^ α_stab / Y) * (1 + 1 / Y ^ α_stab) := by field_simp [hY_pos.ne', hYa_pos.ne']
      have hlog1 : Real.log (1 + 1 / Y ^ α_stab) ≤ 1 / Y ^ α_stab := by
        have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / Y ^ α_stab); linarith
      have hYa_ge_Y : Y ≤ Y ^ α_stab := by
        calc Y = Y ^ (1 : ℝ) := (Real.rpow_one Y).symm
          _ ≤ Y ^ α_stab := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab])
      have hinv_le : 1 / Y ^ α_stab ≤ 1 / Y := one_div_le_one_div_of_le hY_pos hYa_ge_Y
      calc Real.log ((b : ℝ) / (a : ℝ)) ≤ Real.log ((Y ^ α_stab / Y) * (1 + 1 / Y ^ α_stab)) :=
            Real.log_le_log (div_pos hb_pos ha_pos) hba_le
        _ = Real.log (Y ^ α_stab / Y) + Real.log (1 + 1 / Y ^ α_stab) :=
            Real.log_mul (div_pos hYa_pos hY_pos).ne' (by positivity)
        _ ≤ (α_stab - 1) * Real.log Y + 1 / Y := by linarith [hlog_eq, hlog1, hinv_le]
    have hlo_log : (α_stab - 1) * Real.log Y - 1 / Y ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
      have hba_ge : (Y ^ α_stab / Y) / (1 + 1 / Y) ≤ (b : ℝ) / (a : ℝ) := by
        have hb_ge : Y ^ α_stab ≤ (b : ℝ) := Nat.le_ceil _
        calc (Y ^ α_stab / Y) / (1 + 1 / Y) = Y ^ α_stab / (Y + 1) := by field_simp [hY_pos.ne']
          _ ≤ (b : ℝ) / (a : ℝ) := div_le_div₀ hb_pos.le hb_ge ha_pos ha_lt.le
      have hlog1 : Real.log (1 + 1 / Y) ≤ 1 / Y := by
        have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / Y); linarith only [this]
      calc (α_stab - 1) * Real.log Y - 1 / Y ≤ Real.log (Y ^ α_stab / Y) - Real.log (1 + 1 / Y) := by linarith only [hlog_eq, hlog1]
        _ = Real.log ((Y ^ α_stab / Y) / (1 + 1 / Y)) := (Real.log_div (div_pos hYa_pos hY_pos).ne' (by positivity)).symm
        _ ≤ Real.log ((b : ℝ) / (a : ℝ)) := Real.log_le_log (by positivity) hba_ge
    have hinvY : 1 / Y ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hY2
    have h4Y : 4 / Y ≤ 2 := by rw [show 4 / Y = 4 * (1 / Y) by ring]; linarith only [hinvY]
    rw [abs_le]; constructor <;> linarith only [hlo_log, hhi_log, hinvY, h4Y, hwb.1, hwb.2]
  have hcoeff_bd : |Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3) / oddShellWeight Y α_stab - 2 / Real.log (4 / 3)| ≤
      12000 / (L : ℝ) := by
    have heq : Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3) / oddShellWeight Y α_stab - 2 / Real.log (4 / 3) =
        (Real.log ((b : ℝ) / (a : ℝ)) - 2 * oddShellWeight Y α_stab) / (Real.log (4 / 3) * oddShellWeight Y α_stab) := by
      field_simp [hc43.ne', hw_pos.ne']
    rw [heq, abs_div, abs_of_pos (mul_pos hc43 hw_pos)]
    have hden : (1 / 2400 : ℝ) * (L : ℝ) ≤ Real.log (4 / 3) * oddShellWeight Y α_stab := by
      calc (1 / 2400 : ℝ) * (L : ℝ) = (1 / 6 : ℝ) * ((1 / 400 : ℝ) * (L : ℝ)) := by ring
        _ ≤ Real.log (4 / 3) * oddShellWeight Y α_stab := mul_le_mul hc43_6 hw_ge_L400 (by positivity) (by positivity)
    calc |Real.log ((b : ℝ) / (a : ℝ)) - 2 * oddShellWeight Y α_stab| / (Real.log (4 / 3) * oddShellWeight Y α_stab)
        ≤ 5 / ((1 / 2400 : ℝ) * (L : ℝ)) := div_le_div₀ (by positivity) hba_diff (by positivity) hden
      _ = 12000 / (L : ℝ) := by ring
  have htt_le_2L : (50 * (tt_log L : ℝ)) / (L : ℝ) ≤ 50 * ((tt_log L : ℝ) * (tq_sqrt L : ℝ) / (L : ℝ)) := by
    have hsq : (1 : ℝ) ≤ (tq_sqrt L : ℝ) := by
      dsimp [tq_sqrt]; exact_mod_cast (Nat.le_sqrt.mpr (by omega) : 1 ≤ Nat.sqrt L)
    calc (50 * (tt_log L : ℝ)) / (L : ℝ) = 50 * ((tt_log L : ℝ) / (L : ℝ)) := by ring
      _ ≤ 50 * ((tt_log L : ℝ) * (tq_sqrt L : ℝ) / (L : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (le_mul_of_one_le_right (Nat.cast_nonneg _) hsq) hL_r_pos.le) (by norm_num)
  have htt_div := tt_log_mul_tq_sqrt_div_le hx
  dsimp only at htt_div
  have heq_sum : ∑ z ∈ Finset.Icc 0 B,
      |sumCoarseT_card B a b z / oddShellWeight Y α_stab - (2 / Real.log (4 / 3)) * K_coarse B z| =
      |Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3) / oddShellWeight Y α_stab - 2 / Real.log (4 / 3)| *
        ∑ z ∈ Finset.Icc 0 B, K_coarse B z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hKz := K_coarse_nonneg B z
    have h1 : sumCoarseT_card B a b z / oddShellWeight Y α_stab - (2 / Real.log (4 / 3)) * K_coarse B z =
        (Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3) / oddShellWeight Y α_stab - 2 / Real.log (4 / 3)) *
          K_coarse B z := by
      unfold sumCoarseT_card; ring
    rw [h1, abs_mul, abs_of_nonneg hKz]
  rw [heq_sum]
  calc |Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3) / oddShellWeight Y α_stab - 2 / Real.log (4 / 3)| *
        ∑ z ∈ Finset.Icc 0 B, K_coarse B z
      ≤ (12000 / (L : ℝ)) * (50 * (tt_log L : ℝ)) :=
        mul_le_mul hcoeff_bd hKc_sum (Finset.sum_nonneg fun z _ => K_coarse_nonneg B z) (by positivity)
    _ = 12000 * ((50 * (tt_log L : ℝ)) / (L : ℝ)) := by ring
    _ ≤ 12000 * (50 * ((tt_log L : ℝ) * (tq_sqrt L : ℝ) / (L : ℝ))) := mul_le_mul_of_nonneg_left htt_le_2L (by norm_num)
    _ ≤ 12000 * (50 * (2 * (Real.log x) ^ (-c_stab))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htt_div (by norm_num)) (by norm_num)
    _ = 1200000 * (Real.log x) ^ (-c_stab) := by ring

open Classical in
private theorem sum_abs_passDist_sub_K_coarse_le :
    ∃ C_some : ℝ, 0 < C_some ∧ ∀ x Y : ℝ, X₀_stab ≤ x → x ^ α_stab ≤ Y → Y ≤ x ^ (α_stab ^ 2) →
      ∑ z ∈ Finset.Icc 0 ⌊x⌋₊,
        |passDist ⌊x⌋₊ (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) -
          (2 / Real.log (4 / 3)) * K_coarse ⌊x⌋₊ z| ≤
        C_some * (Real.log x) ^ (-c_stab) := by
  obtain ⟨C_osc, hC_osc_pos, hosc⟩ := syracIterDist_fine_scale_osc_decay 40
  let C_some : ℝ := 2000000000 + 2 * (8 : ℝ) ^ 21 * (201 : ℝ) ^ 40 * C_osc + 1400000
  refine ⟨C_some, by positivity, fun x Y hx hY_lo hY_hi => ?_⟩
  set B : ℕ := ⌊x⌋₊
  set L : ℕ := Nat.log 2 B
  set k_c : ℕ := tk_coarse L
  set a : ℕ := ⌈Y⌉₊
  set b : ℕ := ⌈Y ^ α_stab⌉₊
  have h4_le_X0 : (4 : ℝ) ≤ X₀_stab := by
    dsimp [X₀_stab]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hlogx_neg_nn : 0 ≤ (Real.log x) ^ (-c_stab) :=
    Real.rpow_nonneg (Real.log_pos (by linarith)).le _
  have hstep1 := sumCoarse_step1_le hx hY_lo hY_hi
  have hstep2 := sumCoarse_step2_le hx hY_lo hY_hi
  have hstep3 := sumCoarse_step3_le hx hY_lo hY_hi
  have hstep4 := sumCoarse_step4_le hC_osc_pos hosc hx hY_lo hY_hi
  have hstep5 := sumCoarse_step5_le hx hY_lo hY_hi
  have hstep6 := sumCoarse_step6_le hx hY_lo hY_hi
  have htri_z : ∀ z ∈ Finset.Icc 0 B,
      |passDist B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) - (2 / Real.log (4 / 3)) * K_coarse B z| ≤
        |passDist B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) - sumCoarseT_int B a b L z / oddShellWeight Y α_stab| +
        |sumCoarseT_int B a b L z / oddShellWeight Y α_stab - sumCoarseT_geom B a b L z / oddShellWeight Y α_stab| +
        |sumCoarseT_geom B a b L z / oddShellWeight Y α_stab - sumCoarseT_dist B a b L z / oddShellWeight Y α_stab| +
        |sumCoarseT_dist B a b L z / oddShellWeight Y α_stab - sumCoarseT_osc B a b L k_c z / oddShellWeight Y α_stab| +
        |sumCoarseT_osc B a b L k_c z / oddShellWeight Y α_stab - sumCoarseT_card B a b z / oddShellWeight Y α_stab| +
        |sumCoarseT_card B a b z / oddShellWeight Y α_stab - (2 / Real.log (4 / 3)) * K_coarse B z| := by
    intro z _
    have h1 := abs_sub_le (passDist B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z))
      (sumCoarseT_int B a b L z / oddShellWeight Y α_stab) ((2 / Real.log (4 / 3)) * K_coarse B z)
    have h2 := abs_sub_le (sumCoarseT_int B a b L z / oddShellWeight Y α_stab)
      (sumCoarseT_geom B a b L z / oddShellWeight Y α_stab) ((2 / Real.log (4 / 3)) * K_coarse B z)
    have h3 := abs_sub_le (sumCoarseT_geom B a b L z / oddShellWeight Y α_stab)
      (sumCoarseT_dist B a b L z / oddShellWeight Y α_stab) ((2 / Real.log (4 / 3)) * K_coarse B z)
    have h4 := abs_sub_le (sumCoarseT_dist B a b L z / oddShellWeight Y α_stab)
      (sumCoarseT_osc B a b L k_c z / oddShellWeight Y α_stab) ((2 / Real.log (4 / 3)) * K_coarse B z)
    have h5 := abs_sub_le (sumCoarseT_osc B a b L k_c z / oddShellWeight Y α_stab)
      (sumCoarseT_card B a b z / oddShellWeight Y α_stab) ((2 / Real.log (4 / 3)) * K_coarse B z)
    linarith
  calc ∑ z ∈ Finset.Icc 0 B,
        |passDist B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) - (2 / Real.log (4 / 3)) * K_coarse B z|
      ≤ ∑ z ∈ Finset.Icc 0 B,
          (|passDist B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) - sumCoarseT_int B a b L z / oddShellWeight Y α_stab| +
           |sumCoarseT_int B a b L z / oddShellWeight Y α_stab - sumCoarseT_geom B a b L z / oddShellWeight Y α_stab| +
           |sumCoarseT_geom B a b L z / oddShellWeight Y α_stab - sumCoarseT_dist B a b L z / oddShellWeight Y α_stab| +
           |sumCoarseT_dist B a b L z / oddShellWeight Y α_stab - sumCoarseT_osc B a b L k_c z / oddShellWeight Y α_stab| +
           |sumCoarseT_osc B a b L k_c z / oddShellWeight Y α_stab - sumCoarseT_card B a b z / oddShellWeight Y α_stab| +
           |sumCoarseT_card B a b z / oddShellWeight Y α_stab - (2 / Real.log (4 / 3)) * K_coarse B z|) :=
        Finset.sum_le_sum htri_z
    _ ≤ C_some * (Real.log x) ^ (-c_stab) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib, Finset.sum_add_distrib]
        refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hstep1 hstep2) hstep3) hstep4) hstep5) hstep6) ?_
        have h27 : (25 + 160000 : ℝ) * (Real.log x) ^ (-c_stab) + (Real.log x) ^ (-c_stab) +
            (Real.log x) ^ (-c_stab) + (8 : ℝ) ^ 21 * (201 : ℝ) ^ 40 * C_osc * 2 * (Real.log x) ^ (-c_stab) +
            2000000000 * (Real.log x) ^ (-c_stab) + 1200000 * (Real.log x) ^ (-c_stab) =
            (2001360027 + 2 * (8 : ℝ) ^ 21 * (201 : ℝ) ^ 40 * C_osc) * (Real.log x) ^ (-c_stab) := by ring
        rw [h27]
        refine mul_le_mul_of_nonneg_right ?_ hlogx_neg_nn
        dsimp [C_some]
        have hCeq : (2000000000 : ℝ) + 2 * (8 : ℝ) ^ 21 * (201 : ℝ) ^ 40 * C_osc + 1400000 =
            2001400000 + 2 * (8 : ℝ) ^ 21 * (201 : ℝ) ^ 40 * C_osc := by ring
        rw [hCeq]
        exact add_le_add (show (2001360027 : ℝ) ≤ 2001400000 by norm_num) le_rfl

/-- Unconditional logarithmic first-passage stabilization (`SyracuseFirstPassageStabilization`)
    established via the two-stage backward Syracuse coupling, `K_coarse`, `syracIterDist_fine_scale_osc_decay`,
    and harmonic shell deviation bounds. -/
theorem syracuse_first_passage_stabilization : SyracuseFirstPassageStabilization := by
  obtain ⟨C_some, hC_some_pos, hsome⟩ := sum_abs_passDist_sub_K_coarse_le
  let C_tot : ℝ := 4000 + 2 * C_some
  have h4_le_X0 : 4 ≤ X₀_stab := by
    dsimp [X₀_stab]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  refine ⟨α_stab, c_stab, C_tot, X₀_stab, by norm_num [α_stab], by norm_num [c_stab],
    by positivity, h4_le_X0, fun x hx => ?_⟩
  have hx_pos : 0 < x := by linarith
  have h1x : 1 ≤ x := by linarith
  have hY1_hi : x ^ α_stab ≤ x ^ (α_stab ^ 2) :=
    Real.rpow_le_rpow_of_exponent_le h1x (by norm_num [α_stab])
  have hnone1 := passDist_none_le_of_shell hx (le_rfl : x ^ α_stab ≤ x ^ α_stab) hY1_hi
  have hnone2 := passDist_none_le_of_shell hx hY1_hi (le_rfl : x ^ (α_stab ^ 2) ≤ x ^ (α_stab ^ 2))
  have hsome1 := hsome x (x ^ α_stab) hx le_rfl hY1_hi
  have hsome2 := hsome x (x ^ (α_stab ^ 2)) hx hY1_hi le_rfl
  have hlog_nn : 0 ≤ (Real.log x) ^ (-c_stab) :=
    Real.rpow_nonneg (Real.log_pos (by linarith)).le _
  refine ⟨le_trans hnone1 (mul_le_mul_of_nonneg_right (by dsimp [C_tot]; linarith) hlog_nn), ?_⟩
  unfold optTvDist
  have hnone_diff :
      |passDist ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab) none -
        passDist ⌊x⌋₊ (oddShellPMF (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab) none| ≤
      4000 * (Real.log x) ^ (-c_stab) := by
    have h01 : 0 ≤ passDist ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab) none := by
      unfold passDist oddShellPMF oddShellWeight
      exact Finset.sum_nonneg fun _ _ => by
        split_ifs
        · exact div_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
        · exact le_rfl
    have h02 : 0 ≤ passDist ⌊x⌋₊ (oddShellPMF (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab) none := by
      unfold passDist oddShellPMF oddShellWeight
      exact Finset.sum_nonneg fun _ _ => by
        split_ifs
        · exact div_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
        · exact le_rfl
    rw [abs_le]; constructor <;> linarith
  have hsome_diff :
      ∑ z ∈ Finset.Icc 0 ⌊x⌋₊,
        |passDist ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab) (some z) -
          passDist ⌊x⌋₊ (oddShellPMF (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab) (some z)| ≤
      2 * C_some * (Real.log x) ^ (-c_stab) := by
    calc ∑ z ∈ Finset.Icc 0 ⌊x⌋₊, _
        ≤ ∑ z ∈ Finset.Icc 0 ⌊x⌋₊,
            (|passDist ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab) (some z) -
                (2 / Real.log (4 / 3)) * K_coarse ⌊x⌋₊ z| +
             |passDist ⌊x⌋₊ (oddShellPMF (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab) (some z) -
                (2 / Real.log (4 / 3)) * K_coarse ⌊x⌋₊ z|) :=
          Finset.sum_le_sum fun z _ => by
            have := abs_sub_le
              (passDist ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab) (some z))
              ((2 / Real.log (4 / 3)) * K_coarse ⌊x⌋₊ z)
              (passDist ⌊x⌋₊ (oddShellPMF (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab) (some z))
            rw [abs_sub_comm ((2 / Real.log (4 / 3)) * K_coarse ⌊x⌋₊ z)] at this
            exact this
      _ = ∑ z ∈ Finset.Icc 0 ⌊x⌋₊, _ + ∑ z ∈ Finset.Icc 0 ⌊x⌋₊, _ := Finset.sum_add_distrib
      _ ≤ C_some * (Real.log x) ^ (-c_stab) + C_some * (Real.log x) ^ (-c_stab) := add_le_add hsome1 hsome2
      _ = 2 * C_some * (Real.log x) ^ (-c_stab) := by ring
  dsimp [C_tot]; linarith

/-- **Unconditional Formalization of Terence Tao (2019), Theorem 1.3 (`TaoAlmostBoundedOrbits`):**
    Almost all Collatz orbits in logarithmic density attain arbitrarily small values (`minCollatz n < f n`)
    for every unbounded monotone-eventually cutoff `f : ℕ → ℕ`. -/
theorem tao_almost_bounded_orbits : TaoAlmostBoundedOrbits :=
  firstPassageStabilization_implies_taoAlmostBoundedOrbits syracuse_first_passage_stabilization

end
end CollatzSynthesis

/- APAF Bioinformatics | FirstPassageStabilizationMain.lean | Approved | 2026-12-07 -/
