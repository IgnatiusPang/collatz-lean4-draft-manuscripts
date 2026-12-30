/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCBSplineAbelRenewalCore
import PostTaoBridge.OddCBSplineCoarseBackwardBase
import PostTaoBridge.OddCBSplineFourierDecouplingBase
import PostTaoBridge.OddCBSplineSmoothedStabStepsBase

/-!
# Five-Step `L¹` B-Spline Stabilisation (`k = 2 * A + 60`)

Assembles the 5-step `L¹` stabilisation `bspline_optTvDist_stab_uncond` for
`bsplineShellPMF (2 * A + 60) Y α_stab` on `Y ∈ [x^α_stab, x^(α_stab^2)]` against
`(2 / Real.log (4 / 3)) * K_coarseC_A c A ⌊x⌋₊ z hc3`, importing Steps 1 to 3 and
`SgFun`/`SdFun`/`ScFun` from `OddCBSplineSmoothedStabStepsBase`:
4. `OddCBSplineAbelRenewalCore.bspline_finite_renewal_sum_approx (2 * A + 25)` on good `l₀` and
   `tupleBad_A_le` + `sum_z_l1_zmid_error_le_odd_c_A` on bad `l₀`.
5. `bsplineShellWeight_approx` (`Δ * log 2 / 4 + O(k / Y)`).

Zero `MeasureTheory` in exported statements, zero `maxHeartbeats`, zero `sorry`, zero
`native_decide`.
-/

namespace PostTaoBridge.OddCBSplineSmoothedStabBase

open scoped BigOperators Classical
open Real
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCLogAveragingPassOptBase
open PostTaoBridge.OddCLogAveragingOddShellsAndBijectionCore
open PostTaoBridge.OddCFirstPassageChernoffAndParamsBase
open PostTaoBridge.OddCFirstPassageNoneTailCore
open PostTaoBridge.OddCFirstPassageCoarseCouplingCore
open PostTaoBridge.OddCFirstPassageShellBadTailCore
open PostTaoBridge.OddCFirstPassageBadTrajAndInteriorCore
open PostTaoBridge.OddCFirstPassageTrajGoodBackwardCore
open PostTaoBridge.OddCFirstPassageStabilizationMainCore
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCTwistedProposition117Core
open PostTaoBridge.OddCUnconditionalOneStepRecursionCore
open PostTaoBridge.OddCBSplineCharFuncBase
open PostTaoBridge.OddCBSplineFourierFejerBase
open PostTaoBridge.OddCBSplineRenewalInversionBase
open PostTaoBridge.OddCBSplineAbelRemainderBase
open PostTaoBridge.OddCBSplineAbelRenewalCore
open PostTaoBridge.OddCBSplineScaledChernoffAndCoverBase
open PostTaoBridge.OddCBSplineScaledTailCore
open PostTaoBridge.OddCBSplineCoarseBackwardBase
open PostTaoBridge.OddCBSplineFourierDecouplingBase
open PostTaoBridge.OddCBSplineSmoothedStabStepsBase

noncomputable section

/-- Step 4: Abel renewal inversion on good `l₀` and `tupleBad_A_le` on bad `l₀`. -/
private lemma bspline_step4_le {c A : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (hA : 1 ≤ A)
    {C_ren L_ren : ℝ} (hC_ren : 0 < C_ren)
    (hren : ∀ (L M : ℕ) (Au Δ : ℝ), L_ren ≤ (L : ℝ) → (L : ℝ) / 200 ≤ Au → Au ≤ (L : ℝ) / 4 →
      (L : ℝ) / 200 ≤ Δ → Δ ≤ (L : ℝ) / 4 →
      (L : ℝ) / 40 ≤ (M : ℝ) * muS - (Au + Δ) → (M : ℝ) ≤ (L : ℝ) →
      |(∑ m ∈ Finset.Icc 1 M, geomRealTupleExpect m (fun l =>
          trapezoidBSpline ((2 * A + 25) + 35) Δ ((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) - Au))) -
        (Δ / 2) / muS| ≤ C_ren * (L : ℝ) ^ (-((2 * A + 25 : ℕ) : ℝ)))
    {x Y : ℝ} (hx : X0_stab_cA c A ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2))
    (hL_ren : L_ren ≤ (Nat.log 2 ⌊x⌋₊ : ℝ)) :
    let B := ⌊x⌋₊; let k := kBSplineOfA A; let Δ := (α_stab - 1) * log2R Y
    let W := bsplineShellWeight k Y α_stab
    ∑ z ∈ Finset.Icc 0 B, |ScFun c A B hc3 Y Δ z / W - (((Δ / 2) / muS) * K_coarseC_A c A B z hc3) / W| ≤
      (2 * C_ren + 4) * (8 : ℝ) ^ (A + 20) * (4 : ℝ) ^ A * (Real.log x) ^ (-(A : ℝ)) := by
  intro B k Δ W
  set L := Nat.log 2 B; set k_c := tk_coarse L; set M := tM_max L; set A_ren := 2 * A + 25
  set M_ren := M - 2 * k_c
  obtain ⟨hL_A, hc_L⟩ := L_ge_L0_A_of_x hx
  have hL32 : 2 ^ 32 ≤ L := (A_scale_extra_facts hL_A).2.2.2.2.2
  have hsb := bspline_shell_delta_bounds hx hY_lo hY_hi
  have hW_ge1 : 1 ≤ W := hsb.2.2.2.2.1
  have hW_pos : 0 < W := by linarith
  have hk_eq : k = A_ren + 35 := by dsimp [k, kBSplineOfA, A_ren]
  have hkc_pos : 1 ≤ k_c := by dsimp [k_c, tk_coarse]; omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔ_pos : 0 < Δ := by
    have : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL32
    linarith [hsb.2.2.1]
  have hlogx_nn : 0 ≤ (Real.log x) ^ (-(A : ℝ)) := Real.rpow_nonneg (Real.log_pos (by
    have := (x_ge_four_and_Y200 hx hY_lo).1; linarith)).le _
  have h2D := two_pow_tD_jump_A_le (A := A) hL32
  have hinvL := inv_L_pow_le_log_pow_neg hx
  have : NeZero (3 ^ k_c) := neZero_three_pow k_c
  let GoodL0 : List ℕ → Prop := fun l₀ => 2 * k_c ≤ l₀.sum + tDelta_1_A A L ∧ l₀.sum ≤ 2 * k_c + tDelta_1_A A L
  let err_g : ℝ := C_ren * (L : ℝ) ^ (-(A_ren : ℝ))
  let err_b : ℝ := (M_ren : ℝ) + (Δ / 2) / muS
  let badDist : ZMod (3 ^ k_c) → ℝ := fun v =>
    geomRealTupleExpect k_c (fun l₀ => if syracIterOffset (halfMod3Pow k_c) l₀ = v ∧ ¬ GoodL0 l₀ then (1 : ℝ) else 0)
  have hbad_nn : ∀ v, 0 ≤ badDist v := fun v =>
    (geomRealTupleExpect_mono_of_bd k_c 1 (by norm_num) (fun _ => 0) _ (fun _ _ _ => ⟨le_rfl, by norm_num⟩)
      (fun _ _ _ => by split_ifs <;> norm_num) (fun _ _ _ => by split_ifs <;> norm_num)).trans_eq' (geomRealTupleExpect_zero _)
  have hbad_sum : ∑ v : ZMod (3 ^ k_c), badDist v ≤ (1 / 2 : ℝ) ^ ((2 * A + 24) * tt_log L) := by
    have hswap : ∑ v : ZMod (3 ^ k_c), badDist v = geomRealTupleExpect k_c (fun l₀ => if ¬ GoodL0 l₀ then (1 : ℝ) else 0) := by
      dsimp only [badDist]
      rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ k_c 1 (by norm_num) _
        (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
      refine geomRealTupleExpect_congr_len k_c _ _ fun l₀ _ _ => ?_
      by_cases hg : GoodL0 l₀
      · simp [hg]
      · simp only [hg, not_false_eq_true, and_true, ↓reduceIte]; rw [Finset.sum_ite_eq]; simp
    rw [hswap]
    exact tupleBad_A_le hL32 hkc_pos (by dsimp [k_c, tk_coarse, M, tM_max]; omega) _ fun _ _ _ _ h1 h2 => ⟨h1, h2⟩
  have hpt_v : ∀ (z : ℕ) (l₁ : List ℕ), CoarseValidC_A c A B z hc3 l₁ →
      let zm := zMidOfC c L z l₁
      let v := (mulOddCEquiv (c : ℤ) k_c (by omega)).symm ((zm : ℕ) : ZMod (3 ^ k_c))
      |(∑ m' ∈ Finset.Icc (k_c + 1) (M - k_c), coarseBSplineWeight k Δ (log2R (Y / (zm : ℝ))) k_c m' v) -
        ((Δ / 2) / muS) * syracIterDist k_c k_c v| ≤
      err_g * syracIterDist k_c k_c v + err_b * badDist v := by
    intro z l₁ hcv zm v
    let F_in : List ℕ → ℝ := fun l₀ => ∑ m'' ∈ Finset.Icc 1 M_ren, geomRealTupleExpect m'' (fun l₂ =>
      trapezoidBSpline (A_ren + 35) Δ ((l₂.sum : ℝ) - (m'' : ℝ) * (Real.log 3 / Real.log 2) -
        (log2R (Y / (zm : ℝ)) + (k_c : ℝ) * log2R 3 - (l₀.sum : ℝ))))
    have hg_exp_bd : ∀ (m'' : ℕ) (a : ℝ),
        0 ≤ geomRealTupleExpect m'' (fun l₂ => trapezoidBSpline (A_ren + 35) Δ ((l₂.sum : ℝ) - (m'' : ℝ) * a)) ∧
        geomRealTupleExpect m'' (fun l₂ => trapezoidBSpline (A_ren + 35) Δ ((l₂.sum : ℝ) - (m'' : ℝ) * a)) ≤ 1 := fun m'' a =>
      ⟨(geomRealTupleExpect_mono_of_bd m'' 1 (by norm_num) (fun _ => 0) _ (fun _ _ _ => ⟨le_rfl, by norm_num⟩)
        (fun _ _ _ => trapezoidBSpline_mem_Icc (by omega) hΔ_pos _) (fun _ _ _ => (trapezoidBSpline_mem_Icc (by omega) hΔ_pos _).1)).trans_eq' (geomRealTupleExpect_zero _),
       (geomRealTupleExpect_mono_of_bd m'' 1 (by norm_num) _ (fun _ => 1) (fun _ _ _ => trapezoidBSpline_mem_Icc (by omega) hΔ_pos _)
        (fun _ _ _ => ⟨by norm_num, le_rfl⟩) (fun _ _ _ => (trapezoidBSpline_mem_Icc (by omega) hΔ_pos _).2)).trans_eq (geomRealTupleExpect_const_one _)⟩
    have hF_bd : ∀ l₀ : List ℕ, 0 ≤ F_in l₀ ∧ F_in l₀ ≤ (M_ren : ℝ) := fun l₀ => by
      have h1 : ∀ m'' ∈ Finset.Icc 1 M_ren,
          0 ≤ geomRealTupleExpect m'' (fun l₂ => trapezoidBSpline (A_ren + 35) Δ ((l₂.sum : ℝ) - (m'' : ℝ) * (Real.log 3 / Real.log 2) - (log2R (Y / (zm : ℝ)) + (k_c : ℝ) * log2R 3 - (l₀.sum : ℝ)))) ∧
          geomRealTupleExpect m'' (fun l₂ => trapezoidBSpline (A_ren + 35) Δ ((l₂.sum : ℝ) - (m'' : ℝ) * (Real.log 3 / Real.log 2) - (log2R (Y / (zm : ℝ)) + (k_c : ℝ) * log2R 3 - (l₀.sum : ℝ)))) ≤ 1 := fun m'' _ =>
        ⟨(geomRealTupleExpect_mono_of_bd m'' 1 (by norm_num) (fun _ => 0) _ (fun _ _ _ => ⟨le_rfl, by norm_num⟩)
          (fun _ _ _ => trapezoidBSpline_mem_Icc (by omega) hΔ_pos _) (fun _ _ _ => (trapezoidBSpline_mem_Icc (by omega) hΔ_pos _).1)).trans_eq' (geomRealTupleExpect_zero _),
         (geomRealTupleExpect_mono_of_bd m'' 1 (by norm_num) _ (fun _ => 1) (fun _ _ _ => trapezoidBSpline_mem_Icc (by omega) hΔ_pos _)
          (fun _ _ _ => ⟨by norm_num, le_rfl⟩) (fun _ _ _ => (trapezoidBSpline_mem_Icc (by omega) hΔ_pos _).2)).trans_eq (geomRealTupleExpect_const_one _)⟩
      exact ⟨Finset.sum_nonneg fun m'' hm'' => (h1 m'' hm'').1,
        (Finset.sum_le_sum fun m'' hm'' => (h1 m'' hm'').2).trans_eq (by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; simp)⟩
    have hsum_cb : ∑ m' ∈ Finset.Icc (k_c + 1) (M - k_c), coarseBSplineWeight k Δ (log2R (Y / (zm : ℝ))) k_c m' v =
        geomRealTupleExpect k_c (fun l₀ => if syracIterOffset (halfMod3Pow k_c) l₀ = v then F_in l₀ else 0) := by
      unfold coarseBSplineWeight
      rw [← geomRealTupleExpect_finset_sum_of_bd (Finset.Icc (k_c + 1) (M - k_c)) k_c 1 (by norm_num) _
        (fun m' _ l₀ _ _ => by
          split_ifs
          · exact ⟨(geomRealTupleExpect_mono_of_bd (m' - k_c) 1 (by norm_num) (fun _ => 0) _ (fun _ _ _ => ⟨le_rfl, by norm_num⟩)
              (fun _ _ _ => trapezoidBSpline_mem_Icc (by omega) hΔ_pos _) (fun _ _ _ => (trapezoidBSpline_mem_Icc (by omega) hΔ_pos _).1)).trans_eq' (geomRealTupleExpect_zero _),
              (geomRealTupleExpect_mono_of_bd (m' - k_c) 1 (by norm_num) _ (fun _ => 1) (fun _ _ _ => trapezoidBSpline_mem_Icc (by omega) hΔ_pos _)
              (fun _ _ _ => ⟨by norm_num, le_rfl⟩) (fun _ _ _ => (trapezoidBSpline_mem_Icc (by omega) hΔ_pos _).2)).trans_eq (geomRealTupleExpect_const_one _)⟩
          · norm_num)]
      refine geomRealTupleExpect_congr_len k_c _ _ fun l₀ _ _ => ?_
      split_ifs
      · refine Finset.sum_bij (fun m' _ => m' - k_c)
          (fun m' hm' => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hm'; dsimp [M_ren]; omega))
          (fun x hx y hy h => by have := Finset.mem_Icc.mp hx; have := Finset.mem_Icc.mp hy; omega)
          (fun m'' hm'' => ⟨m'' + k_c, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hm''; dsimp [M_ren] at *; omega), by omega⟩)
          (fun m' hm' => geomRealTupleExpect_congr_len (m' - k_c) _ _ fun l₂ _ _ => by
            have hm := (Finset.mem_Icc.mp hm').1
            rw [hk_eq]; congr 1
            have hmc : (m' : ℝ) = ((m' - k_c : ℕ) : ℝ) + (k_c : ℝ) := by exact_mod_cast (show m' = (m' - k_c) + k_c by omega)
            rw [hmc]; dsimp [log2R]; ring)
      · simp
    have hpt_l0 : ∀ l₀ : List ℕ, |F_in l₀ - (Δ / 2) / muS| ≤ err_g + (if ¬ GoodL0 l₀ then err_b else 0) := fun l₀ => by
      by_cases hg : GoodL0 l₀
      · simp only [hg, not_true_eq_false, ↓reduceIte, add_zero]
        have hw := au_prime_window_bounds hc_odd hc3 hx hY_lo hY_hi rfl hcv hg.1 hg.2
        exact hren L M_ren (log2R (Y / (zm : ℝ)) + (k_c : ℝ) * log2R 3 - (l₀.sum : ℝ)) Δ hL_ren hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2
      · simp only [hg, not_false_eq_true, ↓reduceIte]
        have := hF_bd l₀
        have hdm : 0 ≤ (Δ / 2) / muS := div_nonneg (by positivity) muS_pos.le
        have heg : 0 ≤ err_g := by dsimp [err_g]; positivity
        rw [abs_le]; dsimp [err_b]; constructor <;> linarith
    have hE_bd : 0 ≤ err_b ∧ 0 ≤ err_g := ⟨add_nonneg (Nat.cast_nonneg _) (div_nonneg (by positivity) muS_pos.le), by dsimp [err_g]; positivity⟩
    let f₁ : List ℕ → ℝ := fun l₀ => if syracIterOffset (halfMod3Pow k_c) l₀ = v then F_in l₀ else 0
    let f₂ : List ℕ → ℝ := fun l₀ => if syracIterOffset (halfMod3Pow k_c) l₀ = v then (Δ / 2) / muS else 0
    let ge : List ℕ → ℝ := fun l₀ => (if syracIterOffset (halfMod3Pow k_c) l₀ = v then err_g else 0) +
      (if syracIterOffset (halfMod3Pow k_c) l₀ = v ∧ ¬ GoodL0 l₀ then err_b else 0)
    have hdm : 0 ≤ (Δ / 2) / muS := div_nonneg (by positivity) muS_pos.le
    have hB2 : 0 ≤ 2 * err_b + err_g := by linarith [hE_bd.1, hE_bd.2]
    have hf1_bd : ∀ l₀, 0 ≤ f₁ l₀ ∧ f₁ l₀ ≤ err_b := fun l₀ => by
      dsimp only [f₁, err_b]; split_ifs
      · exact ⟨(hF_bd l₀).1, by linarith [(hF_bd l₀).2]⟩
      · exact ⟨le_rfl, by linarith [Nat.cast_nonneg (α := ℝ) M_ren]⟩
    have hf2_bd : ∀ l₀, 0 ≤ f₂ l₀ ∧ f₂ l₀ ≤ err_b := fun l₀ => by
      dsimp only [f₂, err_b]; split_ifs
      · exact ⟨hdm, by linarith [Nat.cast_nonneg (α := ℝ) M_ren]⟩
      · exact ⟨le_rfl, by linarith [Nat.cast_nonneg (α := ℝ) M_ren]⟩
    have hge_bd : ∀ l₀, 0 ≤ ge l₀ ∧ ge l₀ ≤ err_b + err_g := fun l₀ => by
      dsimp only [ge]
      refine ⟨add_nonneg (by split_ifs <;> linarith [hE_bd.2]) (by split_ifs <;> linarith [hE_bd.1]), ?_⟩
      have h1 : (if syracIterOffset (halfMod3Pow k_c) l₀ = v then err_g else 0) ≤ err_g := by split_ifs <;> linarith [hE_bd.2]
      have h2 : (if syracIterOffset (halfMod3Pow k_c) l₀ = v ∧ ¬ GoodL0 l₀ then err_b else 0) ≤ err_b := by split_ifs <;> linarith [hE_bd.1]
      linarith
    have hE_ge : geomRealTupleExpect k_c ge = err_g * syracIterDist k_c k_c v + err_b * badDist v := by
      rw [show ge = _ from rfl, geomRealTupleExpect_add_of_bd k_c (err_g + err_b) (by linarith [hE_bd.1, hE_bd.2]) _ _
        (fun _ _ _ => by split_ifs <;> exact ⟨by linarith [hE_bd.2], by linarith [hE_bd.1, hE_bd.2]⟩)
        (fun _ _ _ => by split_ifs <;> exact ⟨by linarith [hE_bd.1], by linarith [hE_bd.1, hE_bd.2]⟩)]
      congr 1
      · unfold syracIterDist; rw [← geomRealTupleExpect_mul_left]; exact geomRealTupleExpect_congr_len k_c _ _ fun _ _ _ => by split_ifs <;> ring
      · dsimp only [badDist]; rw [← geomRealTupleExpect_mul_left]; exact geomRealTupleExpect_congr_len k_c _ _ fun _ _ _ => by split_ifs <;> ring
    have hE_f2 : geomRealTupleExpect k_c f₂ = ((Δ / 2) / muS) * syracIterDist k_c k_c v := by
      unfold syracIterDist; rw [← geomRealTupleExpect_mul_left]; exact geomRealTupleExpect_congr_len k_c _ _ fun _ _ _ => by dsimp only [f₂]; split_ifs <;> ring
    have hpos : geomRealTupleExpect k_c f₁ ≤ geomRealTupleExpect k_c f₂ + geomRealTupleExpect k_c ge := by
      rw [← geomRealTupleExpect_add_of_bd k_c (err_b + err_g) (by linarith [hE_bd.1, hE_bd.2]) f₂ ge
        (fun l₀ _ _ => ⟨(hf2_bd l₀).1, by linarith [(hf2_bd l₀).2, hE_bd.2]⟩) (fun l₀ _ _ => hge_bd l₀)]
      exact geomRealTupleExpect_mono_of_bd k_c (2 * err_b + err_g) hB2 f₁ (fun l₀ => f₂ l₀ + ge l₀)
        (fun l₀ _ _ => ⟨(hf1_bd l₀).1, by linarith [(hf1_bd l₀).2, hE_bd.1, hE_bd.2]⟩)
        (fun l₀ _ _ => ⟨add_nonneg (hf2_bd l₀).1 (hge_bd l₀).1, by linarith [(hf2_bd l₀).2, (hge_bd l₀).2]⟩)
        (fun l₀ _ _ => by
          by_cases ho : syracIterOffset (halfMod3Pow k_c) l₀ = v
          · have := (abs_le.mp (hpt_l0 l₀)).2
            dsimp only [f₁, f₂, ge]; simp only [ho, true_and, ↓reduceIte]; linarith
          · dsimp only [f₁, f₂, ge]; simp [ho])
    have hneg : geomRealTupleExpect k_c f₂ ≤ geomRealTupleExpect k_c f₁ + geomRealTupleExpect k_c ge := by
      rw [← geomRealTupleExpect_add_of_bd k_c (err_b + err_g) (by linarith [hE_bd.1, hE_bd.2]) f₁ ge
        (fun l₀ _ _ => ⟨(hf1_bd l₀).1, by linarith [(hf1_bd l₀).2, hE_bd.2]⟩) (fun l₀ _ _ => hge_bd l₀)]
      exact geomRealTupleExpect_mono_of_bd k_c (2 * err_b + err_g) hB2 f₂ (fun l₀ => f₁ l₀ + ge l₀)
        (fun l₀ _ _ => ⟨(hf2_bd l₀).1, by linarith [(hf2_bd l₀).2, hE_bd.1, hE_bd.2]⟩)
        (fun l₀ _ _ => ⟨add_nonneg (hf1_bd l₀).1 (hge_bd l₀).1, by linarith [(hf1_bd l₀).2, (hge_bd l₀).2]⟩)
        (fun l₀ _ _ => by
          by_cases ho : syracIterOffset (halfMod3Pow k_c) l₀ = v
          · have := (abs_le.mp (hpt_l0 l₀)).1
            dsimp only [f₁, f₂, ge]; simp only [ho, true_and, ↓reduceIte]; linarith
          · dsimp only [f₁, f₂, ge]; simp [ho])
    rw [hsum_cb]; change |geomRealTupleExpect k_c f₁ - ((Δ / 2) / muS) * syracIterDist k_c k_c v| ≤ _
    rw [abs_le]; constructor <;> linarith [hpos, hneg, hE_ge, hE_f2]
  let ef : ZMod (3 ^ k_c) → ℝ := fun u =>
    err_g * syracIterDist k_c k_c ((mulOddCEquiv (c : ℤ) k_c (by omega)).symm u) +
    err_b * badDist ((mulOddCEquiv (c : ℤ) k_c (by omega)).symm u)
  have hef_nn : ∀ u, 0 ≤ ef u := fun u => add_nonneg
    (mul_nonneg (by dsimp [err_g]; positivity) (syracIterDist_nonneg _ _ _))
    (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (div_nonneg (by positivity) muS_pos.le)) (hbad_nn _))
  have hsum_bd : ∑ z ∈ Finset.Icc 0 B, |ScFun c A B hc3 Y Δ z - ((Δ / 2) / muS) * K_coarseC_A c A B z hc3| ≤
      2 * (2 : ℝ) ^ tD_jump_A A L * (err_g + err_b * (1 / 2 : ℝ) ^ ((2 * A + 24) * tt_log L)) := by
    have hrew_z : ∀ z : ℕ, |ScFun c A B hc3 Y Δ z - ((Δ / 2) / muS) * K_coarseC_A c A B z hc3| ≤
        ∑ l₁ ∈ GoodCoarseFinsetC_A c A B z hc3, ((3 : ℝ) ^ k_c / (zMidOfC c L z l₁ : ℝ)) * ef ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ k_c)) := fun z => by
      dsimp only [ScFun, K_coarseC_A]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l₁ hl₁ => ?_)
      rw [← Finset.mul_sum, show ((3 : ℝ) ^ k_c / (zMidOfC c L z l₁ : ℝ)) *
          (∑ m' ∈ Finset.Icc (k_c + 1) (M - k_c), coarseBSplineWeight k Δ (log2R (Y / (zMidOfC c L z l₁ : ℝ))) k_c m'
            ((mulOddCEquiv (c : ℤ) k_c (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ k_c)))) -
          ((Δ / 2) / muS) * (syracIterDist k_c k_c ((mulOddCEquiv (c : ℤ) k_c (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ k_c))) *
            ((3 : ℝ) ^ k_c / (zMidOfC c L z l₁ : ℝ))) =
          ((3 : ℝ) ^ k_c / (zMidOfC c L z l₁ : ℝ)) *
            ((∑ m' ∈ Finset.Icc (k_c + 1) (M - k_c), coarseBSplineWeight k Δ (log2R (Y / (zMidOfC c L z l₁ : ℝ))) k_c m'
              ((mulOddCEquiv (c : ℤ) k_c (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ k_c)))) -
            ((Δ / 2) / muS) * syracIterDist k_c k_c ((mulOddCEquiv (c : ℤ) k_c (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ k_c)))) by ring,
        abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hpt_v z l₁ (mem_goodCoarseFinsetC_A_iff.mp hl₁).2) (by positivity)
    have hsz := sum_z_l1_zmid_error_le_odd_c_A hc_odd hc3 hL_A hc_L (by dsimp [k_c, tk_coarse, M, tM_max]; omega : k_c ≤ M) ef hef_nn
    dsimp only at hsz
    have hsum_ef : ∑ u : ZMod (3 ^ k_c), ef u ≤ err_g + err_b * (1 / 2 : ℝ) ^ ((2 * A + 24) * tt_log L) := by
      dsimp only [ef]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Equiv.sum_comp (mulOddCEquiv (c : ℤ) k_c (by omega)).symm (syracIterDist k_c k_c),
        Equiv.sum_comp (mulOddCEquiv (c : ℤ) k_c (by omega)).symm badDist,
        syracIterDist_sum_eq_one k_c k_c, mul_one]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hbad_sum (add_nonneg (Nat.cast_nonneg _) (div_nonneg (by positivity) muS_pos.le)))
    exact (Finset.sum_le_sum fun z _ => hrew_z z).trans (hsz.trans (mul_le_mul_of_nonneg_left hsum_ef (by positivity)))
  have herr_b_le : err_b ≤ 2 * (L : ℝ) := by
    have h1 : (M_ren : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by dsimp [M_ren, M, tM_max]; have := Nat.mul_div_le L 33; omega : M_ren ≤ L)
    have h2 : (Δ / 2) / muS ≤ (L : ℝ) := (div_le_div₀ (by positivity) (by linarith [hsb.2.2.2.1] : Δ / 2 ≤ (L : ℝ) / 80) (by norm_num) muS_gt_two_fifths.le).trans (by linarith)
    dsimp only [err_b]; linarith
  have ht1 : 2 * (2 : ℝ) ^ tD_jump_A A L * err_g ≤ 2 * C_ren * (8 : ℝ) ^ (A + 20) * (4 : ℝ) ^ A * (Real.log x) ^ (-(A : ℝ)) := by
    have hLA : (L : ℝ) ^ (A + 20) * (L : ℝ) ^ (-(A_ren : ℝ)) ≤ (L : ℝ) ^ (-(A : ℝ)) := by
      rw [← Real.rpow_natCast (L : ℝ) (A + 20), ← Real.rpow_add hL_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ L)) (by dsimp [A_ren]; push_cast; linarith)
    calc _ ≤ 2 * ((8 : ℝ) ^ (A + 20) * (L : ℝ) ^ (A + 20)) * (C_ren * (L : ℝ) ^ (-(A_ren : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2D (by norm_num)) (mul_nonneg hC_ren.le (Real.rpow_nonneg hL_pos.le _))
      _ = 2 * C_ren * (8 : ℝ) ^ (A + 20) * ((L : ℝ) ^ (A + 20) * (L : ℝ) ^ (-(A_ren : ℝ))) := by ring
      _ ≤ 2 * C_ren * (8 : ℝ) ^ (A + 20) * ((4 : ℝ) ^ A * (Real.log x) ^ (-(A : ℝ))) :=
          mul_le_mul_of_nonneg_left (hLA.trans hinvL) (by positivity)
      _ = _ := by ring
  have ht2 : 2 * (2 : ℝ) ^ tD_jump_A A L * (err_b * (1 / 2 : ℝ) ^ ((2 * A + 24) * tt_log L)) ≤
      4 * (8 : ℝ) ^ (A + 20) * (4 : ℝ) ^ A * (Real.log x) ^ (-(A : ℝ)) := by
    have hpw : (2 : ℝ) ^ tD_jump_A A L * (1 / 2 : ℝ) ^ ((2 * A + 24) * tt_log L) = (1 / 2 : ℝ) ^ ((A + 4) * tt_log L) := by
      dsimp [tD_jump_A]
      rw [show (2 * A + 24) * tt_log L = (A + 20) * tt_log L + (A + 4) * tt_log L by ring, pow_add, ← mul_assoc,
        show (2 : ℝ) ^ ((A + 20) * tt_log L) * (1 / 2 : ℝ) ^ ((A + 20) * tt_log L) = 1 by rw [← mul_pow]; norm_num, one_mul]
    calc _ ≤ 2 * (2 : ℝ) ^ tD_jump_A A L * (2 * (L : ℝ) * (1 / 2 : ℝ) ^ ((2 * A + 24) * tt_log L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right herr_b_le (by positivity)) (by positivity)
      _ = 4 * (L : ℝ) * ((2 : ℝ) ^ tD_jump_A A L * (1 / 2 : ℝ) ^ ((2 * A + 24) * tt_log L)) := by ring
      _ = 4 * ((L : ℝ) * (1 / 2 : ℝ) ^ tt_log L) * (1 / 2 : ℝ) ^ (3 * tt_log L) * (1 / 2 : ℝ) ^ (A * tt_log L) := by
          rw [hpw, show (A + 4) * tt_log L = tt_log L + 3 * tt_log L + A * tt_log L by ring, pow_add, pow_add]; ring
      _ ≤ 4 * 1 * 1 * (Real.log x) ^ (-(A : ℝ)) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (L_mul_half_pow_tt_log_le_one L) (by norm_num))
            (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) (by norm_num))
            (half_pow_A_le_log_pow_neg hx) (by positivity) (by norm_num)
      _ ≤ _ := by
          have h1 : (1 : ℝ) ≤ (8 : ℝ) ^ (A + 20) * (4 : ℝ) ^ A :=
            one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
          calc 4 * 1 * 1 * (Real.log x) ^ (-(A : ℝ))
              = 4 * (1 * (Real.log x) ^ (-(A : ℝ))) := by ring
            _ ≤ 4 * ((8 : ℝ) ^ (A + 20) * (4 : ℝ) ^ A * (Real.log x) ^ (-(A : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hlogx_nn) (by norm_num)
            _ = _ := by ring
  rw [show ∑ z ∈ Finset.Icc 0 B, |ScFun c A B hc3 Y Δ z / W - (((Δ / 2) / muS) * K_coarseC_A c A B z hc3) / W| =
      (∑ z ∈ Finset.Icc 0 B, |ScFun c A B hc3 Y Δ z - ((Δ / 2) / muS) * K_coarseC_A c A B z hc3|) / W by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by rw [← sub_div, abs_div, abs_of_pos hW_pos]]
  refine ((div_le_div_of_nonneg_right hsum_bd hW_pos.le).trans (div_le_self (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) (add_nonneg (mul_nonneg hC_ren.le (Real.rpow_nonneg hL_pos.le _)) (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (div_nonneg (by positivity) muS_pos.le)) (pow_nonneg (by norm_num) _)))) hW_ge1)).trans ?_
  linarith

/-- Step 5: B-spline shell weight normalisation error (`O(k / Y)`). -/
private lemma bspline_step5_le {c A : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (hA : 1 ≤ A)
    {x Y : ℝ} (hx : X0_stab_cA c A ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    let B := ⌊x⌋₊; let k := kBSplineOfA A; let Δ := (α_stab - 1) * log2R Y
    let W := bsplineShellWeight k Y α_stab
    ∑ z ∈ Finset.Icc 0 B, |(((Δ / 2) / muS) * K_coarseC_A c A B z hc3) / W -
        (2 / Real.log (4 / 3)) * K_coarseC_A c A B z hc3| ≤
      400000 * ((32 * (k : ℝ) + 4) * (8 : ℝ) ^ (A + 20)) * (Real.log x) ^ (-(A : ℝ)) := by
  intro B k Δ W
  set L := Nat.log 2 B
  obtain ⟨hL_A, hc_L⟩ := L_ge_L0_A_of_x hx
  have hpar := A_scale_extra_facts hL_A
  have hL32 : 2 ^ 32 ≤ L := hpar.2.2.2.2.2
  have hsb := bspline_shell_delta_bounds hx hY_lo hY_hi
  have hW_ge1 : 1 ≤ W := hsb.2.2.2.2.1
  have hW_pos : 0 < W := by linarith
  have hk_pos : 1 ≤ k := by dsimp [k, kBSplineOfA]; omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogx_nn : 0 ≤ (Real.log x) ^ (-(A : ℝ)) := Real.rpow_nonneg (Real.log_pos (by
    have := (x_ge_four_and_Y200 hx hY_lo).1; linarith)).le _
  have hKc := sum_K_coarseC_A_le hc_odd hc3 hL_A hc_L
  have hwb := abs_le.mp (bsplineShellWeight_approx (k := k) hk_pos (x_ge_four_and_Y200 hx hY_lo).2.2)
  have hmu_l2 : muS * Real.log 2 = Real.log (4 / 3) := by
    dsimp [muS]
    rw [sub_mul, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne',
      show (2 : ℝ) * Real.log 2 - Real.log 3 = Real.log (4 / 3) by
        rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring]
  have h43_pos : 0 < Real.log (4 / 3) := by rw [← hmu_l2]; exact mul_pos muS_pos (Real.log_pos (by norm_num))
  have hcoef : |((Δ / 2) / muS) / W - 2 / Real.log (4 / 3)| ≤ 400000 * ((32 * (k : ℝ) + 4) / Y) / (L : ℝ) := by
    have hΔl2 : Δ * Real.log 2 / 4 = ((α_stab - 1) * Real.log Y) / 4 := by
      dsimp [Δ, log2R]; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    have hdiff : |W - Δ * Real.log 2 / 4| ≤ (32 * (k : ℝ) + 4) / Y := by rw [hΔl2]; exact abs_le.mpr hwb
    rw [show ((Δ / 2) / muS) / W - 2 / Real.log (4 / 3) = (2 * (Δ * Real.log 2 / 4 - W)) / (Real.log (4 / 3) * W) by
      rw [← hmu_l2]; field_simp [muS_pos.ne', (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', hW_pos.ne']; ring,
      abs_div, abs_mul, abs_of_pos (by norm_num), abs_of_pos (mul_pos h43_pos hW_pos), abs_sub_comm]
    have h43_6 : (1 / 6 : ℝ) ≤ Real.log (4 / 3) := by
      have h := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ (4 / 3 : ℝ) ^ 3 by norm_num)
      rw [Real.log_pow] at h; linarith [Real.log_two_gt_d9]
    have hY_pos : 0 < Y := by linarith [(x_ge_four_and_Y200 hx hY_lo).2.2]
    have hden : (L : ℝ) / 9600 ≤ Real.log (4 / 3) * W := by
      calc (L : ℝ) / 9600 = (1 / 6 : ℝ) * ((L : ℝ) / 1600) := by ring
        _ ≤ Real.log (4 / 3) * W := mul_le_mul h43_6 hsb.2.2.2.2.2.2 (by positivity) h43_pos.le
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hdiff (by norm_num)) (by positivity) hden).trans (by
      rw [show 2 * ((32 * (k : ℝ) + 4) / Y) / ((L : ℝ) / 9600) = 19200 * ((32 * (k : ℝ) + 4) / Y) / (L : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith [show 0 ≤ (32 * (k : ℝ) + 4) / Y by positivity]) hL_pos.le)
  have hterm_eq : ∑ z ∈ Finset.Icc 0 B, |(((Δ / 2) / muS) * K_coarseC_A c A B z hc3) / W -
      (2 / Real.log (4 / 3)) * K_coarseC_A c A B z hc3| =
      |((Δ / 2) / muS) / W - 2 / Real.log (4 / 3)| * ∑ z ∈ Finset.Icc 0 B, K_coarseC_A c A B z hc3 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by
      rw [show ((Δ / 2) / muS) * K_coarseC_A c A B z hc3 / W - 2 / Real.log (4 / 3) * K_coarseC_A c A B z hc3 =
        (((Δ / 2) / muS) / W - 2 / Real.log (4 / 3)) * K_coarseC_A c A B z hc3 by ring,
        abs_mul, abs_of_nonneg (K_coarseC_A_nonneg _ _ _ _ _)]
  rw [hterm_eq]
  have hY_ge : (2 : ℝ) ^ L ≤ Y := by
    have hB_ne : ⌊x⌋₊ ≠ 0 := by
      intro h0
      have hL0 : L = 0 := by change Nat.log 2 ⌊x⌋₊ = 0; rw [h0, Nat.log_zero_right]
      have : 2 ^ 32 ≤ 0 := hL32.trans_eq hL0
      norm_num at this
    exact (by exact_mod_cast Nat.pow_log_le_self 2 hB_ne : (2 : ℝ) ^ L ≤ ⌊x⌋₊).trans
      ((Nat.floor_le (by linarith [(x_ge_four_and_Y200 hx hY_lo).1])).trans (x_ge_four_and_Y200 hx hY_lo).2.1)
  have h2L_inv : (2 : ℝ) ^ tD_jump_A A L / Y ≤ (1 / 2 : ℝ) ^ (A * tt_log L) := by
    have hexp : tD_jump_A A L + A * tt_log L ≤ L := by
      have hp1 : 1000000 * tD_jump_A A L ≤ L := hpar.2.2.2.2.1
      have hp2 : A * tt_log L ≤ tD_jump_A A L := by
        dsimp [tD_jump_A]; exact Nat.mul_le_mul_right (tt_log L) (by omega)
      omega
    rw [div_le_iff₀ (by linarith [(x_ge_four_and_Y200 hx hY_lo).2.2])]
    calc (2 : ℝ) ^ tD_jump_A A L
        = (1 / 2 : ℝ) ^ (A * tt_log L) * (2 : ℝ) ^ (tD_jump_A A L + A * tt_log L) := by
            rw [pow_add, mul_left_comm, show (1 / 2 : ℝ) ^ (A * tt_log L) * (2 : ℝ) ^ (A * tt_log L) = 1 by
              rw [← mul_pow]; norm_num, mul_one]
      _ ≤ (1 / 2 : ℝ) ^ (A * tt_log L) * (2 : ℝ) ^ L := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hexp) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hY_ge (by positivity)
  have hY_pos' : 0 < Y := by linarith [(x_ge_four_and_Y200 hx hY_lo).2.2]
  calc _ ≤ (400000 * ((32 * (k : ℝ) + 4) / Y) / (L : ℝ)) * (2 * (2 : ℝ) ^ tD_jump_A A L) :=
        mul_le_mul hcoef hKc (Finset.sum_nonneg fun _ _ => K_coarseC_A_nonneg _ _ _ _ _) (by positivity)
    _ ≤ 400000 * (32 * (k : ℝ) + 4) * ((2 : ℝ) ^ tD_jump_A A L / Y) := by
        have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 2 ≤ L)
        rw [show 400000 * ((32 * (k : ℝ) + 4) / Y) / (L : ℝ) * (2 * (2 : ℝ) ^ tD_jump_A A L) =
          (2 / (L : ℝ)) * (400000 * (32 * (k : ℝ) + 4) * ((2 : ℝ) ^ tD_jump_A A L / Y)) by ring]
        exact (mul_le_mul_of_nonneg_right ((div_le_one hL_pos).mpr hL2) (by positivity)).trans_eq (one_mul _)
    _ ≤ 400000 * (32 * (k : ℝ) + 4) * (Real.log x) ^ (-(A : ℝ)) :=
        mul_le_mul_of_nonneg_left (h2L_inv.trans (half_pow_A_le_log_pow_neg hx)) (by positivity)
    _ ≤ _ := by
        have h1 : (1 : ℝ) ≤ (8 : ℝ) ^ (A + 20) := one_le_pow₀ (by norm_num)
        calc 400000 * (32 * (k : ℝ) + 4) * (Real.log x) ^ (-(A : ℝ))
            = 400000 * ((32 * (k : ℝ) + 4) * 1) * (Real.log x) ^ (-(A : ℝ)) := by ring
          _ ≤ 400000 * ((32 * (k : ℝ) + 4) * (8 : ℝ) ^ (A + 20)) * (Real.log x) ^ (-(A : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by norm_num)) hlogx_nn

/-- **Unconditional Arbitrary-`A` B-Spline `optTvDist` Stabilisation.** -/
theorem bspline_optTvDist_stab_uncond {c A : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (hA : 1 ≤ A) :
    ∃ C_A X_A : ℝ, 0 < C_A ∧ 4 ≤ X_A ∧ ∀ x : ℝ, X_A ≤ x →
      let k := kBSplineOfA A
      passDistC c ⌊x⌋₊ (bsplineShellPMF k (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab) none ≤ C_A * (Real.log x) ^ (-(A : ℝ)) ∧
      optTvDist ⌊x⌋₊ (passDistC c ⌊x⌋₊ (bsplineShellPMF k (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab))
        (passDistC c ⌊x⌋₊ (bsplineShellPMF k (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab)) ≤
        C_A * (Real.log x) ^ (-(A : ℝ)) := by
  set k : ℕ := kBSplineOfA A; set A_ren : ℕ := 2 * A + 25; set p_deg : ℕ := 2 * A + 26
  obtain ⟨C_ren, L_ren, hC_ren, _hL_ren4, hren⟩ := bspline_finite_renewal_sum_approx A_ren (by omega)
  obtain ⟨C_osc, hC_osc, hosc⟩ := syrTwistedDist_fine_scale_osc_decay tao_twisted_proposition_1_17_uncond p_deg
  let X_A : ℝ := max (X0_stab_cA c A) ((2 : ℝ) ^ (((Nat.ceil L_ren + 1 : ℕ) : ℝ)))
  have hX4 : 4 ≤ X_A :=
    le_trans (by
      dsimp [X₀_stab]
      exact (by norm_num : (4 : ℝ) = 2 ^ (2 : ℝ)).trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)))
      (((X₀_stab_le_X₀_stab_c c).trans (X0_stab_c_le_X0_stab_cA c A)).trans (le_max_left _ _))
  let C_1 : ℝ := 36
  let C_2 : ℝ := 8 * (8 : ℝ) ^ (A + 20) * (4 : ℝ) ^ A
  let C_3 : ℝ := (4 * (2 / Real.pi) * (400 * (k : ℝ)) ^ k + (C_osc / (80 * Real.pi)) * (201 : ℝ) ^ p_deg) * 2 * (8 : ℝ) ^ (A + 20) * (4 : ℝ) ^ A
  let C_4 : ℝ := (2 * C_ren + 4) * (8 : ℝ) ^ (A + 20) * (4 : ℝ) ^ A
  let C_5 : ℝ := 400000 * ((32 * (k : ℝ) + 4) * (8 : ℝ) ^ (A + 20))
  let C_some : ℝ := C_1 + C_2 + C_3 + C_4 + C_5
  let C_A : ℝ := 64 + 2 * C_some
  have hsome : ∀ x Y : ℝ, X_A ≤ x → x ^ α_stab ≤ Y → Y ≤ x ^ (α_stab ^ 2) →
      ∑ z ∈ Finset.Icc 0 ⌊x⌋₊, |passDistC c ⌊x⌋₊ (bsplineShellPMF k Y α_stab) (oddShell Y α_stab) (some z) -
        (2 / Real.log (4 / 3)) * K_coarseC_A c A ⌊x⌋₊ z hc3| ≤ C_some * (Real.log x) ^ (-(A : ℝ)) := by
    intro x Y hx_A hY_lo hY_hi
    have hx : X0_stab_cA c A ≤ x := (le_max_left _ _).trans hx_A
    set B := ⌊x⌋₊; set L := Nat.log 2 B; set Δ := (α_stab - 1) * log2R Y; set W := bsplineShellWeight k Y α_stab
    have hL_ren : L_ren ≤ (L : ℝ) := by
      have h1f := Nat.lt_floor_add_one x
      have h2f : (B : ℝ) + 1 ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self Nat.one_lt_two B
      have hlt : (2 : ℝ) ^ ((Nat.ceil L_ren + 1 : ℕ) : ℝ) < (2 : ℝ) ^ ((L + 1 : ℕ) : ℝ) :=
        lt_of_le_of_lt ((le_max_right _ _).trans hx_A) (by rw [Real.rpow_natCast]; linarith)
      have hn : Nat.ceil L_ren + 1 < L + 1 := by exact_mod_cast (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hlt
      exact (Nat.le_ceil L_ren).trans (by exact_mod_cast (by omega : Nat.ceil L_ren ≤ L))
    have h1 := bspline_step1_le hc_odd hc3 hA hx hY_lo hY_hi
    have h2 := bspline_step2_le hc_odd hc3 hA hx hY_lo hY_hi
    have h3 := bspline_step3_le hc_odd hc3 hA hC_osc hosc hx hY_lo hY_hi
    have h4 := bspline_step4_le hc_odd hc3 hA hC_ren hren hx hY_lo hY_hi hL_ren
    have h5 := bspline_step5_le hc_odd hc3 hA hx hY_lo hY_hi
    have htri : ∀ z ∈ Finset.Icc 0 B,
        |passDistC c B (bsplineShellPMF k Y α_stab) (oddShell Y α_stab) (some z) - (2 / Real.log (4 / 3)) * K_coarseC_A c A B z hc3| ≤
        |passDistC c B (bsplineShellPMF k Y α_stab) (oddShell Y α_stab) (some z) - SgFun c A B hc3 Y Δ z / W| +
        |SgFun c A B hc3 Y Δ z / W - SdFun c A B hc3 Y Δ z / W| +
        |SdFun c A B hc3 Y Δ z / W - ScFun c A B hc3 Y Δ z / W| +
        |ScFun c A B hc3 Y Δ z / W - (((Δ / 2) / muS) * K_coarseC_A c A B z hc3) / W| +
        |(((Δ / 2) / muS) * K_coarseC_A c A B z hc3) / W - (2 / Real.log (4 / 3)) * K_coarseC_A c A B z hc3| := fun z _ => by
      have := abs_sub_le (passDistC c B (bsplineShellPMF k Y α_stab) (oddShell Y α_stab) (some z)) (SgFun c A B hc3 Y Δ z / W) ((2 / Real.log (4 / 3)) * K_coarseC_A c A B z hc3)
      have := abs_sub_le (SgFun c A B hc3 Y Δ z / W) (SdFun c A B hc3 Y Δ z / W) ((2 / Real.log (4 / 3)) * K_coarseC_A c A B z hc3)
      have := abs_sub_le (SdFun c A B hc3 Y Δ z / W) (ScFun c A B hc3 Y Δ z / W) ((2 / Real.log (4 / 3)) * K_coarseC_A c A B z hc3)
      have := abs_sub_le (ScFun c A B hc3 Y Δ z / W) ((((Δ / 2) / muS) * K_coarseC_A c A B z hc3) / W) ((2 / Real.log (4 / 3)) * K_coarseC_A c A B z hc3)
      linarith
    refine (Finset.sum_le_sum htri).trans ?_
    simp only [Finset.sum_add_distrib]
    dsimp [C_some, C_1, C_2, C_3, C_4, C_5] at *
    linarith
  refine ⟨C_A, X_A, by positivity, hX4, fun x hx_A => ?_⟩
  have hx : X0_stab_cA c A ≤ x := (le_max_left _ _).trans hx_A
  have hY1_hi : x ^ α_stab ≤ x ^ (α_stab ^ 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab])
  have hn1 := passDistC_bspline_none_le_A hc_odd (by dsimp [k, kBSplineOfA]; omega) hx le_rfl hY1_hi (bspline_shell_delta_bounds hx le_rfl hY1_hi).2.1
  have hn2 := passDistC_bspline_none_le_A hc_odd (by dsimp [k, kBSplineOfA]; omega) hx hY1_hi le_rfl (bspline_shell_delta_bounds hx hY1_hi le_rfl).2.1
  have hs1 := hsome x (x ^ α_stab) hx_A le_rfl hY1_hi
  have hs2 := hsome x (x ^ (α_stab ^ 2)) hx_A hY1_hi le_rfl
  have hnn : ∀ Y : ℝ, 1 < Y → 0 ≤ passDistC c ⌊x⌋₊ (bsplineShellPMF k Y α_stab) (oddShell Y α_stab) none := fun Y hY =>
    Finset.sum_nonneg fun n _ => by split_ifs; exact bsplineShellPMF_nonneg (by dsimp [k, kBSplineOfA]; omega) hY (by norm_num [α_stab]) n; exact le_rfl
  have hnd : |passDistC c ⌊x⌋₊ (bsplineShellPMF k (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab) none -
      passDistC c ⌊x⌋₊ (bsplineShellPMF k (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab) none| ≤
      64 * (Real.log x) ^ (-(A : ℝ)) := by
    have := hnn (x ^ α_stab) (by linarith [(x_ge_four_and_Y200 hx le_rfl).2.2])
    have := hnn (x ^ (α_stab ^ 2)) (by linarith [(x_ge_four_and_Y200 hx hY1_hi).2.2])
    rw [abs_le]; constructor <;> linarith
  have hsd : ∑ z ∈ Finset.Icc 0 ⌊x⌋₊, |passDistC c ⌊x⌋₊ (bsplineShellPMF k (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab) (some z) -
      passDistC c ⌊x⌋₊ (bsplineShellPMF k (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab) (some z)| ≤
      2 * C_some * (Real.log x) ^ (-(A : ℝ)) := by
    let T : ℝ → ℕ → ℝ := fun Y z => passDistC c ⌊x⌋₊ (bsplineShellPMF k Y α_stab) (oddShell Y α_stab) (some z)
    let K : ℕ → ℝ := fun z => (2 / Real.log (4 / 3)) * K_coarseC_A c A ⌊x⌋₊ z hc3
    have hpt : ∀ z ∈ Finset.Icc 0 ⌊x⌋₊, |T (x ^ α_stab) z - T (x ^ (α_stab ^ 2)) z| ≤
        |T (x ^ α_stab) z - K z| + |T (x ^ (α_stab ^ 2)) z - K z| := fun z _ => by
      have ht := abs_sub_le (T (x ^ α_stab) z) (K z) (T (x ^ (α_stab ^ 2)) z)
      rwa [abs_sub_comm (K z) (T (x ^ (α_stab ^ 2)) z)] at ht
    calc ∑ z ∈ Finset.Icc 0 ⌊x⌋₊, |T (x ^ α_stab) z - T (x ^ (α_stab ^ 2)) z|
        ≤ ∑ z ∈ Finset.Icc 0 ⌊x⌋₊, (|T (x ^ α_stab) z - K z| + |T (x ^ (α_stab ^ 2)) z - K z|) := Finset.sum_le_sum hpt
      _ = (∑ z ∈ Finset.Icc 0 ⌊x⌋₊, |T (x ^ α_stab) z - K z|) + (∑ z ∈ Finset.Icc 0 ⌊x⌋₊, |T (x ^ (α_stab ^ 2)) z - K z|) := Finset.sum_add_distrib
      _ ≤ C_some * (Real.log x) ^ (-(A : ℝ)) + C_some * (Real.log x) ^ (-(A : ℝ)) := add_le_add hs1 hs2
      _ = 2 * C_some * (Real.log x) ^ (-(A : ℝ)) := by ring
  have hlogx_nn : 0 ≤ (Real.log x) ^ (-(A : ℝ)) := Real.rpow_nonneg (Real.log_pos (by linarith)).le _
  have hCs_nn : 0 ≤ C_some := by dsimp [C_some, C_1, C_2, C_3, C_4, C_5]; positivity
  exact ⟨hn1.trans (mul_le_mul_of_nonneg_right (by dsimp [C_A]; linarith) hlogx_nn), by unfold optTvDist; dsimp [C_A]; linarith⟩

end
end PostTaoBridge.OddCBSplineSmoothedStabBase
/- APAF Bioinformatics | OddCBSplineSmoothedStabBase.lean | Approved | 2026-12-30 -/
