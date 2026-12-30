/- Copyright (c) 2026 Ignatius Pang. SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Tactic
import PostTaoBridge.OddCBSplineAbelRenewalCore
import PostTaoBridge.OddCBSplineCoarseBackwardBase
import PostTaoBridge.OddCBSplineFourierDecouplingBase
/-!
# Five-Step `L¹` B-Spline Stabilisation Helpers (Steps 1 to 3, `k = 2 * A + 60`)

Auxiliary functionals `SgFun`, `SdFun`, `ScFun` and Steps 1 to 3 for `bspline_optTvDist_stab_uncond`.
Steps 1-3: bad-traj + B-spline Lipschitz, fine tail, and Fourier decoupling (`R = 1`).
Reuses public `projMod3Pow_mulOddCEquiv_symm` (no clones). Zero `MeasureTheory`, `maxHeartbeats`, `sorry`, `native_decide`.
-/
namespace PostTaoBridge.OddCBSplineSmoothedStabStepsBase
open scoped BigOperators Classical
open Real PostTaoBridge.TwoThreeAdicResonanceDecoupling PostTaoBridge.TwistedPrefixGoodInjectivity
  PostTaoBridge.TwistedSyracuseCharacteristic PostTaoBridge.TwistedSection6StepDecay
  PostTaoBridge.OddCHalvingTupleTransferBase PostTaoBridge.OddCLogAveragingPassOptBase PostTaoBridge.OddCLogAveragingOddShellsAndBijectionCore PostTaoBridge.OddCFirstPassageChernoffAndParamsBase
  PostTaoBridge.OddCFirstPassageNoneTailCore PostTaoBridge.OddCFirstPassageCoarseCouplingCore   PostTaoBridge.OddCFirstPassageShellBadTailCore PostTaoBridge.OddCFirstPassageBadTrajAndInteriorCore PostTaoBridge.OddCFirstPassageTrajGoodBackwardCore PostTaoBridge.OddCFirstPassageStabilizationMainCore
  PostTaoBridge.OddCModularTwistedTransferCore PostTaoBridge.OddCTwistedProposition117Core PostTaoBridge.OddCUnconditionalOneStepRecursionCore PostTaoBridge.OddCBSplineCharFuncBase
  PostTaoBridge.OddCBSplineFourierFejerBase PostTaoBridge.OddCBSplineRenewalInversionBase   PostTaoBridge.OddCBSplineAbelRemainderBase PostTaoBridge.OddCBSplineAbelRenewalCore PostTaoBridge.OddCBSplineScaledChernoffAndCoverBase PostTaoBridge.OddCBSplineScaledTailCore PostTaoBridge.OddCBSplineCoarseBackwardBase PostTaoBridge.OddCBSplineFourierDecouplingBase

noncomputable section
def SgFun (c A B : ℕ) (hc3 : c % 3 ≠ 0) (Y Δ : ℝ) (z : ℕ) : ℝ :=
  let L := Nat.log 2 B; let k := kBSplineOfA A
  ∑ l₁ ∈ GoodCoarseFinsetC_A c A B z hc3, ∑ m' ∈ Finset.Icc (tk_coarse L + 1) (tM_max L - tk_coarse L),
    ∑ l₂ ∈ InteriorFineListsA c A B m' (zMidOfC c L z l₁) hc3,
      ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum *
        trapezoidBSpline k Δ ((l₂.sum : ℝ) - (m' : ℝ) * log2R 3 - log2R (Y / (zMidOfC c L z l₁ : ℝ)))
def SdFun (c A B : ℕ) (hc3 : c % 3 ≠ 0) (Y Δ : ℝ) (z : ℕ) : ℝ :=
  let L := Nat.log 2 B; let k := kBSplineOfA A
  ∑ l₁ ∈ GoodCoarseFinsetC_A c A B z hc3, ∑ m' ∈ Finset.Icc (tk_coarse L + 1) (tM_max L - tk_coarse L),
    ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * (have := neZero_three_pow m';
      fineBSplineWeight k Δ (log2R (Y / (zMidOfC c L z l₁ : ℝ))) m'
        ((mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m'))))
def ScFun (c A B : ℕ) (hc3 : c % 3 ≠ 0) (Y Δ : ℝ) (z : ℕ) : ℝ :=
  let L := Nat.log 2 B; let k := kBSplineOfA A; let k_c := tk_coarse L
  ∑ l₁ ∈ GoodCoarseFinsetC_A c A B z hc3, ∑ m' ∈ Finset.Icc (k_c + 1) (tM_max L - k_c),
    ((3 : ℝ) ^ k_c / (zMidOfC c L z l₁ : ℝ)) * (have := neZero_three_pow k_c;
      coarseBSplineWeight k Δ (log2R (Y / (zMidOfC c L z l₁ : ℝ))) k_c m'
        ((mulOddCEquiv (c : ℤ) k_c (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ k_c))))
/-- Step 1: bad-trajectory tail + exact backward bijection + B-spline Lipschitz replacement. -/
lemma bspline_step1_le {c A : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (hA : 1 ≤ A)
    {x Y : ℝ} (hx : X0_stab_cA c A ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    let B := ⌊x⌋₊; let k := kBSplineOfA A; let Δ := (α_stab - 1) * log2R Y
    let W := bsplineShellWeight k Y α_stab
    ∑ z ∈ Finset.Icc 0 B,
      |passDistC c B (bsplineShellPMF k Y α_stab) (oddShell Y α_stab) (some z) -
        SgFun c A B hc3 Y Δ z / W| ≤ 36 * (Real.log x) ^ (-(A : ℝ)) := by
  intro B k Δ W
  set L := Nat.log 2 B; set M := tM_max L; set g := trapezoidBSpline k Δ
  obtain ⟨hL_A, hc_L⟩ := L_ge_L0_A_of_x hx
  have hpar := A_scale_extra_facts hL_A
  have hL32 : 2 ^ 32 ≤ L := hpar.2.2.2.2.2
  have hsb := bspline_shell_delta_bounds hx hY_lo hY_hi
  have hW_ge1 : 1 ≤ W := hsb.2.2.2.2.1
  have hW_pos : 0 < W := by linarith
  have hk_pos : 1 ≤ k := by dsimp [k, kBSplineOfA]; omega
  have hΔ_ge1 : 1 ≤ Δ := by
    have : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL32
    linarith [hsb.2.2.1]
  have hΔ_pos : 0 < Δ := by linarith
  have hΔ8 : 1 < Δ / 8 := by
    have : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL32
    linarith [hsb.2.2.1]
  have hbad := bsplineShell_bad_traj_le_A hc_odd hk_pos hx hY_lo hY_hi hsb.2.1
  set D0 := tD0_A A L
  set ε : ℝ := (1 / 2 : ℝ) ^ (D0 + 10)
  have ht34 : 34 ≤ tt_log L := tt_log_ge_34 hL32
  have hD0_ge : 2 * tt_log L + A * tt_log L ≤ D0 := by
    dsimp [D0, tD0_A]
    have h1 : 2 + A ≤ 5 * (2 * A + 26) := by omega
    have := Nat.mul_le_mul_right (tt_log L) h1
    linarith
  have hlip_err : (8 * (k : ℝ) / Δ) * (4 * ε) + ε ≤ (1 / 2 : ℝ) ^ (A * tt_log L) := by
    have hk_2t : 64 * (k : ℝ) ≤ (2 : ℝ) ^ (2 * tt_log L) := by
      have hkL : 64 * k ≤ L := by
        have h1k : 1000 * k ≤ L0_A A := by
          have hlin : 1000 * k ≤ 4 * (1000 * (A + 25) + 5) := by dsimp [k, kBSplineOfA]; omega
          exact hlin.trans (by dsimp [L0_A]; exact le_of_lt Nat.lt_two_pow_self)
        have hL_A' : L0_A A ≤ L := hL_A
        omega
      have hL2 : L ≤ 2 ^ tt_log L :=
        (Nat.le_add_right L 2).trans
          ((Nat.lt_pow_succ_log_self Nat.one_lt_two (L + 2)).le.trans
            (Nat.pow_le_pow_right (by norm_num) (by dsimp [tt_log]; omega)))
      have h2L : 2 ^ tt_log L ≤ 2 ^ (2 * tt_log L) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast hkL.trans (hL2.trans h2L)
    have hbd1 : (8 * (k : ℝ) / Δ) * (4 * ε) + ε ≤ 64 * (k : ℝ) * ε := by
      have hdiv : 8 * (k : ℝ) / Δ ≤ 8 * (k : ℝ) := div_le_self (by positivity) hΔ_ge1
      have hε_nn : 0 ≤ ε := by positivity
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      have hm1 : (8 * (k : ℝ) / Δ) * (4 * ε) ≤ (8 * (k : ℝ)) * (4 * ε) :=
        mul_le_mul_of_nonneg_right hdiv (by positivity)
      linarith [mul_le_mul_of_nonneg_right hk1 hε_nn]
    refine hbd1.trans <| (mul_le_mul_of_nonneg_right hk_2t (by positivity)).trans ?_
    have hsplit_exp : D0 + 10 = 2 * tt_log L + (D0 + 10 - 2 * tt_log L) := by omega
    have hrem : A * tt_log L ≤ D0 + 10 - 2 * tt_log L := by omega
    calc (2 : ℝ) ^ (2 * tt_log L) * ε
        = (2 : ℝ) ^ (2 * tt_log L) * ((1 / 2 : ℝ) ^ (2 * tt_log L) * (1 / 2 : ℝ) ^ (D0 + 10 - 2 * tt_log L)) := by
            dsimp only [ε]; rw [← pow_add, ← hsplit_exp]
      _ = (1 / 2 : ℝ) ^ (D0 + 10 - 2 * tt_log L) := by
            rw [← mul_assoc, show (2 : ℝ) ^ (2 * tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L) = 1 by
              rw [← mul_pow]; norm_num, one_mul]
      _ ≤ (1 / 2 : ℝ) ^ (A * tt_log L) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hrem
  have hY_pos : 0 < Y := by linarith [(x_ge_four_and_Y200 hx hY_lo).2.2]
  have h4ε_le1 : 4 * ε ≤ 1 := by
    have h2D : 2 ≤ D0 + 10 := by omega
    have hp : (1 / 2 : ℝ) ^ (D0 + 10) ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h2D
    dsimp only [ε]; norm_num at hp; linarith
  have hterm_z : ∀ z ∈ Finset.Icc 0 B,
      |passDistC c B (bsplineShellPMF k Y α_stab) (oddShell Y α_stab) (some z) -
        SgFun c A B hc3 Y Δ z / W| ≤
      (∑ n ∈ (oddShell Y α_stab).filter (fun n => passOptC c B n = some z ∧ ¬ TrajTupleGoodA A L (syrHalvingTupleC c M n)),
        bsplineShellPMF k Y α_stab n) +
      ((1 / 2 : ℝ) ^ (A * tt_log L) * ∑ n ∈ (oddShell Y α_stab).filter (fun n => passOptC c B n = some z), (n : ℝ)⁻¹ / W) := by
    intro z _
    let Im := (BSplineTriplesA c A B z hc3).image (fun p => nBackOfC c (zMidOfC c L z p.1) p.2.1 p.2.2)
    have hSg_im : SgFun c A B hc3 Y Δ z = ∑ p ∈ BSplineTriplesA c A B z hc3,
        ((3 : ℝ) ^ p.2.1 / (zMidOfC c L z p.1 : ℝ)) * (1 / 2 : ℝ) ^ p.2.2.sum *
          g ((p.2.2.sum : ℝ) - (p.2.1 : ℝ) * log2R 3 - log2R (Y / (zMidOfC c L z p.1 : ℝ))) := by
      simp only [SgFun, BSplineTriplesA, Finset.sum_sigma]; rfl
    have hpair : ∀ p ∈ BSplineTriplesA c A B z hc3,
        |(if nBackOfC c (zMidOfC c L z p.1) p.2.1 p.2.2 ∈ oddShell Y α_stab
          then g (log2R ((nBackOfC c (zMidOfC c L z p.1) p.2.1 p.2.2 : ℝ) / Y)) /
            (nBackOfC c (zMidOfC c L z p.1) p.2.1 p.2.2 : ℝ) else 0) -
          ((3 : ℝ) ^ p.2.1 / (zMidOfC c L z p.1 : ℝ)) * (1 / 2 : ℝ) ^ p.2.2.sum *
            g ((p.2.2.sum : ℝ) - (p.2.1 : ℝ) * log2R 3 - log2R (Y / (zMidOfC c L z p.1 : ℝ)))| ≤
        (if nBackOfC c (zMidOfC c L z p.1) p.2.1 p.2.2 ∈ oddShell Y α_stab
          then (1 / 2 : ℝ) ^ (A * tt_log L) * (nBackOfC c (zMidOfC c L z p.1) p.2.1 p.2.2 : ℝ)⁻¹ else 0) := by
      intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hl1, hp'⟩
      rcases Finset.mem_sigma.mp hp' with ⟨hm, hl2⟩
      have hcv := (mem_goodCoarseFinsetC_A_iff.mp hl1).2
      have hfl := mem_interiorFineListsA_iff.mp hl2
      have hm_lo : 1 ≤ p.2.1 := by have := (Finset.mem_Icc.mp hm).1; omega
      have hm_hi : p.2.1 ≤ M := ((Finset.mem_Icc.mp hm).2).trans (Nat.sub_le _ _)
      have hf := fineTupleGoodA_inv_approx_nBackC hc_odd hc3 hL_A hc_L hcv hm_lo hm_hi hfl.2.1 hfl.2.2
      set zm := zMidOfC c L z p.1
      set n := nBackOfC c zm p.2.1 p.2.2
      set u := (p.2.2.sum : ℝ) - (p.2.1 : ℝ) * log2R 3 - log2R (Y / (zm : ℝ))
      have hzm_pos : (0 : ℝ) < (zm : ℝ) := Nat.cast_pos.mpr (coarseValidC_A_zMid_props hc_odd hc3 hL_A hc_L hcv).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hf.1
      have hlog_d : |log2R ((n : ℝ) / Y) - u| ≤ 4 * ε := by
        have heq : log2R ((n : ℝ) / Y) - u = log2R ((n : ℝ) / 1) - ((p.2.2.sum : ℝ) - (p.2.1 : ℝ) * log2R 3 + log2R (zm : ℝ)) := by
          rw [div_one]; dsimp only [u, log2R]
          rw [Real.log_div hn_pos.ne' hY_pos.ne', Real.log_div hY_pos.ne' hzm_pos.ne']; ring
        rw [heq]; exact hf.2.2.2.2.2.2.2.2
      change |(if n ∈ oddShell Y α_stab then g (log2R ((n : ℝ) / Y)) / (n : ℝ) else 0) -
        ((3 : ℝ) ^ p.2.1 / (zm : ℝ)) * (1 / 2 : ℝ) ^ p.2.2.sum * g u| ≤
        (if n ∈ oddShell Y α_stab then (1 / 2 : ℝ) ^ (A * tt_log L) * (n : ℝ)⁻¹ else 0)
      by_cases hn_s : n ∈ oddShell Y α_stab
      · simp only [hn_s, ↓reduceIte]
        have hg_bd := trapezoidBSpline_mem_Icc (k := k) hk_pos hΔ_pos u
        have hlip := (trapezoidBSpline_lipschitz (k := k) hk_pos hΔ_pos (log2R ((n : ℝ) / Y)) u).trans
          (mul_le_mul_of_nonneg_left hlog_d (by positivity))
        have hinv_bd : |(n : ℝ)⁻¹ - ((3 : ℝ) ^ p.2.1 / (zm : ℝ)) * (1 / 2 : ℝ) ^ p.2.2.sum| ≤ ε * (n : ℝ)⁻¹ := by
          rw [abs_of_nonneg hf.2.2.2.2.2.2.1]; exact hf.2.2.2.2.2.2.2.1
        rw [show g (log2R ((n : ℝ) / Y)) / (n : ℝ) - ((3 : ℝ) ^ p.2.1 / (zm : ℝ)) * (1 / 2 : ℝ) ^ p.2.2.sum * g u =
          (g (log2R ((n : ℝ) / Y)) - g u) * (n : ℝ)⁻¹ +
            g u * ((n : ℝ)⁻¹ - ((3 : ℝ) ^ p.2.1 / (zm : ℝ)) * (1 / 2 : ℝ) ^ p.2.2.sum) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le), abs_of_nonneg hg_bd.1]
        have hadd := add_le_add (mul_le_mul_of_nonneg_right hlip (inv_nonneg.mpr hn_pos.le))
          (mul_le_mul hg_bd.2 hinv_bd (abs_nonneg _) (by norm_num))
        refine hadd.trans ?_
        calc (8 * (k : ℝ) / Δ * (4 * ε)) * (n : ℝ)⁻¹ + 1 * (ε * (n : ℝ)⁻¹)
            = ((8 * (k : ℝ) / Δ) * (4 * ε) + ε) * (n : ℝ)⁻¹ := by ring
          _ ≤ (1 / 2 : ℝ) ^ (A * tt_log L) * (n : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right hlip_err (inv_nonneg.mpr hn_pos.le)
      · simp only [hn_s, ↓reduceIte, zero_sub, abs_neg]
        have hout : u < Δ / 8 ∨ 7 * Δ / 8 < u := by
          have hnot_ico : n < ⌈Y⌉₊ ∨ ⌈Y ^ α_stab⌉₊ ≤ n := by
            by_contra h; push Not at h; exact hn_s (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h.1, h.2⟩, hf.2.1⟩)
          rcases hnot_ico with hlt | hge
          · left
            have hnY : (n : ℝ) < Y := by by_contra h; push Not at h; exact absurd (Nat.ceil_le.mpr h) (not_le_of_gt hlt)
            have hneg : log2R ((n : ℝ) / Y) < 0 :=
              div_neg_of_neg_of_pos (Real.log_neg (by positivity) ((div_lt_one hY_pos).mpr hnY)) (Real.log_pos (by norm_num))
            linarith [(abs_le.mp hlog_d).1]
          · right
            have hYn : Y ^ α_stab ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hge)
            have hlog_ge : Δ ≤ log2R ((n : ℝ) / Y) := by
              have h1 := Real.log_le_log (Real.rpow_pos_of_pos hY_pos _) hYn
              rw [Real.log_rpow hY_pos] at h1
              dsimp only [Δ, log2R]
              rw [Real.log_div hn_pos.ne' hY_pos.ne', le_div_iff₀ (Real.log_pos (by norm_num))]
              field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']; linarith
            linarith [(abs_le.mp hlog_d).2]
        rw [show g u = 0 from trapezoidBSpline_eq_zero_of_outside hk_pos hΔ_pos hout, mul_zero, abs_zero]
    have hsub_hit : ∀ p ∈ BSplineTriplesA c A B z hc3,
        nBackOfC c (zMidOfC c L z p.1) p.2.1 p.2.2 ∈ oddShell Y α_stab →
        passOptC c B (nBackOfC c (zMidOfC c L z p.1) p.2.1 p.2.2) = some z := fun p hp _ => by
      rcases Finset.mem_sigma.mp hp with ⟨hl1, hp'⟩
      rcases Finset.mem_sigma.mp hp' with ⟨hm, hl2⟩
      have hm_lo : 1 ≤ p.2.1 := by have := (Finset.mem_Icc.mp hm).1; omega
      have hm_hi : p.2.1 ≤ M := ((Finset.mem_Icc.mp hm).2).trans (Nat.sub_le _ _)
      exact (fineTupleGoodA_inv_approx_nBackC hc_odd hc3 hL_A hc_L (mem_goodCoarseFinsetC_A_iff.mp hl1).2
        hm_lo hm_hi (mem_interiorFineListsA_iff.mp hl2).2.1 (mem_interiorFineListsA_iff.mp hl2).2.2).2.2.2.2.1
    have hpass_eq : passDistC c B (bsplineShellPMF k Y α_stab) (oddShell Y α_stab) (some z) =
        (∑ n ∈ (oddShell Y α_stab).filter (fun n => passOptC c B n = some z), g (log2R ((n : ℝ) / Y)) / (n : ℝ)) / W := by
      unfold passDistC bsplineShellPMF; rw [Finset.sum_filter, Finset.sum_div]
      exact Finset.sum_congr rfl fun n hn => by simp only [hn, ↓reduceIte]; split_ifs <;> ring
    have hsplit_im : ∑ n ∈ (oddShell Y α_stab).filter (fun n => passOptC c B n = some z), g (log2R ((n : ℝ) / Y)) / (n : ℝ) =
        (∑ n ∈ ((oddShell Y α_stab).filter (fun n => passOptC c B n = some z)) \ Im, g (log2R ((n : ℝ) / Y)) / (n : ℝ)) +
        ∑ p ∈ BSplineTriplesA c A B z hc3,
          if nBackOfC c (zMidOfC c L z p.1) p.2.1 p.2.2 ∈ oddShell Y α_stab
          then g (log2R ((nBackOfC c (zMidOfC c L z p.1) p.2.1 p.2.2 : ℝ) / Y)) /
            (nBackOfC c (zMidOfC c L z p.1) p.2.1 p.2.2 : ℝ) else 0 := by
      set S := (oddShell Y α_stab).filter (fun n => passOptC c B n = some z)
      have him_eq : ∑ p ∈ BSplineTriplesA c A B z hc3,
            (if nBackOfC c (zMidOfC c L z p.1) p.2.1 p.2.2 ∈ oddShell Y α_stab
             then g (log2R ((nBackOfC c (zMidOfC c L z p.1) p.2.1 p.2.2 : ℝ) / Y)) /
               (nBackOfC c (zMidOfC c L z p.1) p.2.1 p.2.2 : ℝ) else 0) =
          ∑ n ∈ Im ∩ S, g (log2R ((n : ℝ) / Y)) / (n : ℝ) := by
        set T := (BSplineTriplesA c A B z hc3).filter (fun p => nBackOfC c (zMidOfC c L z p.1) p.2.1 p.2.2 ∈ oddShell Y α_stab)
        have hdom : Im ∩ S = T.image (fun p => nBackOfC c (zMidOfC c L z p.1) p.2.1 p.2.2) := by
          ext n; simp only [Im, S, T, Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
          exact ⟨fun ⟨⟨p, hp, heq⟩, hs, _⟩ => ⟨p, ⟨hp, heq ▸ hs⟩, heq⟩,
            fun ⟨p, ⟨hp, hs⟩, heq⟩ => ⟨⟨p, hp, heq⟩, heq ▸ hs, heq ▸ hsub_hit p hp hs⟩⟩
        rw [← Finset.sum_filter, hdom]
        symm
        exact Finset.sum_image (fun p₁ hp₁ p₂ hp₂ heq =>
          bsplineTriplesA_injOn hc_odd hc3 hx z (Finset.mem_filter.mp hp₁).1 (Finset.mem_filter.mp hp₂).1 heq)
      have hset_eq : S \ (Im ∩ S) = S \ Im := by
        ext n; exact ⟨fun h => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1, fun hi => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mpr ⟨hi, (Finset.mem_sdiff.mp h).1⟩)⟩, fun h => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1, fun hi => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hi).1⟩⟩
      have hsd := Finset.sum_sdiff (s₁ := Im ∩ S) (s₂ := S) (f := fun n => g (log2R ((n : ℝ) / Y)) / (n : ℝ)) Finset.inter_subset_right
      rw [hset_eq] at hsd
      rw [him_eq]; exact hsd.symm
    rw [hpass_eq, hsplit_im, hSg_im, ← sub_div, abs_div, abs_of_pos hW_pos, add_sub_assoc]
    refine (div_le_div_of_nonneg_right (abs_add_le _ _) hW_pos.le).trans ?_
    rw [add_div]; refine add_le_add ?_ ?_
    · rw [abs_of_nonneg (Finset.sum_nonneg fun n _ => div_nonneg (trapezoidBSpline_mem_Icc hk_pos hΔ_pos _).1 (Nat.cast_nonneg n))]
      have hsub_b : ((oddShell Y α_stab).filter (fun n => passOptC c B n = some z)) \ Im ⊆
          (oddShell Y α_stab).filter (fun n => passOptC c B n = some z ∧ ¬ TrajTupleGoodA A L (syrHalvingTupleC c M n)) := fun n hn => by
        rcases Finset.mem_sdiff.mp hn with ⟨hhit, hnim⟩
        rcases Finset.mem_filter.mp hhit with ⟨hs, hp⟩
        exact Finset.mem_filter.mpr ⟨hs, hp, fun htg => hnim (trajGoodA_passOptC_backward hc_odd hc3 hx hY_lo hY_hi hs hp htg)⟩
      calc _ ≤ (∑ n ∈ (oddShell Y α_stab).filter (fun n => passOptC c B n = some z ∧ ¬ TrajTupleGoodA A L (syrHalvingTupleC c M n)),
              g (log2R ((n : ℝ) / Y)) / (n : ℝ)) / W :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hsub_b fun n _ _ =>
              div_nonneg (trapezoidBSpline_mem_Icc hk_pos hΔ_pos _).1 (Nat.cast_nonneg n)) hW_pos.le
        _ = _ := by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun n hn => by unfold bsplineShellPMF; simp [(Finset.mem_filter.mp hn).1]; rfl
    · rw [← Finset.sum_sub_distrib, ← Finset.sum_div, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpair).trans ?_)) hW_pos.le
      have hsub_im : ((BSplineTriplesA c A B z hc3).filter (fun p => nBackOfC c (zMidOfC c L z p.1) p.2.1 p.2.2 ∈ oddShell Y α_stab)).image
          (fun p => nBackOfC c (zMidOfC c L z p.1) p.2.1 p.2.2) ⊆ (oddShell Y α_stab).filter (fun n => passOptC c B n = some z) := fun n hn => by
        rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
        rcases Finset.mem_filter.mp hp with ⟨hpt, hns⟩
        exact Finset.mem_filter.mpr ⟨hns, hsub_hit p hpt hns⟩
      rw [← Finset.sum_filter, ← Finset.sum_image (f := fun n : ℕ => (1 / 2 : ℝ) ^ (A * tt_log L) * (n : ℝ)⁻¹)
        (g := fun p => nBackOfC c (zMidOfC c L z p.1) p.2.1 p.2.2)
        (fun p₁ hp₁ p₂ hp₂ heq => bsplineTriplesA_injOn hc_odd hc3 hx z (Finset.mem_filter.mp hp₁).1 (Finset.mem_filter.mp hp₂).1 heq)]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_im fun _ _ _ => by positivity).trans_eq (Finset.mul_sum _ _ _).symm
  refine (Finset.sum_le_sum hterm_z).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdisj : (Finset.Icc 0 B : Set ℕ).PairwiseDisjoint
      (fun z => (oddShell Y α_stab).filter (fun n => passOptC c B n = some z ∧ ¬ TrajTupleGoodA A L (syrHalvingTupleC c M n))) :=
    fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 =>
      hne (Option.some.inj ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1))
  have hdisj2 : (Finset.Icc 0 B : Set ℕ).PairwiseDisjoint
      (fun z => (oddShell Y α_stab).filter (fun n => passOptC c B n = some z)) :=
    fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 =>
      hne (Option.some.inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
  have hs1 : ∑ z ∈ Finset.Icc 0 B,
      ∑ n ∈ (oddShell Y α_stab).filter (fun n => passOptC c B n = some z ∧ ¬ TrajTupleGoodA A L (syrHalvingTupleC c M n)),
        bsplineShellPMF k Y α_stab n ≤ 32 * (Real.log x) ^ (-(A : ℝ)) := by
    rw [← Finset.sum_biUnion hdisj]
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.biUnion_subset.mpr fun _ _ n hn => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2.2⟩)
      fun n _ _ => bsplineShellPMF_nonneg hk_pos (by linarith [(x_ge_four_and_Y200 hx hY_lo).2.2]) (by norm_num [α_stab]) n).trans hbad
  have hs2 : ∑ z ∈ Finset.Icc 0 B, ∑ n ∈ (oddShell Y α_stab).filter (fun n => passOptC c B n = some z), (n : ℝ)⁻¹ / W ≤ 4 := by
    rw [← Finset.sum_biUnion hdisj2, ← Finset.sum_div]
    exact (div_le_div_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
        fun _ _ _ => by positivity) hW_pos.le).trans
      ((div_le_iff₀ hW_pos).mpr hsb.2.2.2.2.2.1)
  have hhp := half_pow_A_le_log_pow_neg hx
  have hm2 : (1 / 2 : ℝ) ^ (A * tt_log L) *
      (∑ z ∈ Finset.Icc 0 B, ∑ n ∈ (oddShell Y α_stab).filter (fun n => passOptC c B n = some z), (n : ℝ)⁻¹ / W) ≤
      (Real.log x) ^ (-(A : ℝ)) * 4 :=
    mul_le_mul hhp hs2 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      (le_trans (by positivity) hhp)
  linarith
/-- Step 2: fine-tuple truncation tail (`O_A((log x)^(-2A-24))`, absorbs `2^tD_jump_A`). -/
lemma bspline_step2_le {c A : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (hA : 1 ≤ A)
    {x Y : ℝ} (hx : X0_stab_cA c A ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    let B := ⌊x⌋₊; let k := kBSplineOfA A; let Δ := (α_stab - 1) * log2R Y
    let W := bsplineShellWeight k Y α_stab
    ∑ z ∈ Finset.Icc 0 B, |SgFun c A B hc3 Y Δ z / W - SdFun c A B hc3 Y Δ z / W| ≤
      8 * (8 : ℝ) ^ (A + 20) * (4 : ℝ) ^ A * (Real.log x) ^ (-(A : ℝ)) := by
  intro B k Δ W
  set L := Nat.log 2 B; set k_c := tk_coarse L; set M := tM_max L; set g := trapezoidBSpline k Δ
  obtain ⟨hL_A, hc_L⟩ := L_ge_L0_A_of_x hx
  have hL32 : 2 ^ 32 ≤ L := (A_scale_extra_facts hL_A).2.2.2.2.2
  have hsb := bspline_shell_delta_bounds hx hY_lo hY_hi
  have hW_ge1 : 1 ≤ W := hsb.2.2.2.2.1
  have hW_pos : 0 < W := by linarith
  have hk_pos : 1 ≤ k := by dsimp [k, kBSplineOfA]; omega
  have hΔ_pos : 0 < Δ := by
    have : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL32
    linarith [hsb.2.2.1]
  have hlogx_nn : 0 ≤ (Real.log x) ^ (-(A : ℝ)) := Real.rpow_nonneg (Real.log_pos (by
    have := (x_ge_four_and_Y200 hx hY_lo).1; linarith)).le _
  have hm_le : ∀ m' ∈ Finset.Icc (k_c + 1) (M - k_c),
      ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinsetC_A c A B z hc3,
        ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * (have := neZero_three_pow m';
          |fineBSplineWeight k Δ (log2R (Y / (zMidOfC c L z l₁ : ℝ))) m'
              ((mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m'))) -
           ∑ l₂ ∈ InteriorFineListsA c A B m' (zMidOfC c L z l₁) hc3,
              (1 / 2 : ℝ) ^ l₂.sum * g ((l₂.sum : ℝ) - (m' : ℝ) * log2R 3 - log2R (Y / (zMidOfC c L z l₁ : ℝ)))|) ≤
      4 * (2 : ℝ) ^ tD_jump_A A L * (1 / 2 : ℝ) ^ ((2 * A + 24) * tt_log L) := by
    intro m' hm'
    have hm_lo : 1 ≤ m' := by have := (Finset.mem_Icc.mp hm').1; omega
    have hm_hi : m' ≤ M := by have := (Finset.mem_Icc.mp hm').2; omega
    have : NeZero (3 ^ m') := neZero_three_pow m'
    have ft := fineTupleTail_sum_le_A hL_A hm_lo hm_hi
    let baseErr : ZMod (3 ^ m') → ℝ := fun w => syracIterDist m' m' w -
      ∑ l₂ ∈ (boundedLists m' (tK_sum L)).filter (fun l₂ => FineTupleGoodA A L m' l₂ ∧ syracIterOffset (halfMod3Pow m') l₂ = w),
        (1 / 2 : ℝ) ^ l₂.sum
    have hpt_g : ∀ z l₁,
        |fineBSplineWeight k Δ (log2R (Y / (zMidOfC c L z l₁ : ℝ))) m'
            ((mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m'))) -
         ∑ l₂ ∈ InteriorFineListsA c A B m' (zMidOfC c L z l₁) hc3,
            (1 / 2 : ℝ) ^ l₂.sum * g ((l₂.sum : ℝ) - (m' : ℝ) * log2R 3 - log2R (Y / (zMidOfC c L z l₁ : ℝ)))| ≤
        baseErr ((mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m'))) := by
      intro z l₁
      set w := (mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m'))
      set Au := log2R (Y / (zMidOfC c L z l₁ : ℝ))
      set Sf := (boundedLists m' (tK_sum L)).filter (fun l₂ => FineTupleGoodA A L m' l₂ ∧ syracIterOffset (halfMod3Pow m') l₂ = w)
      have hif_eq : InteriorFineListsA c A B m' (zMidOfC c L z l₁) hc3 = Sf := by
        ext l₂; simp only [InteriorFineListsA, Sf, Finset.mem_filter, w]
        exact and_congr_right fun _ => and_congr_right fun _ => eq_comm
      rw [hif_eq]
      let fg : List ℕ → ℝ := fun l => if syracIterOffset (halfMod3Pow m') l = w then g ((l.sum : ℝ) - (m' : ℝ) * log2R 3 - Au) else 0
      have hfg_bd : ∀ l : List ℕ, l.length = m' → (∀ a ∈ l, 1 ≤ a) → 0 ≤ fg l ∧ fg l ≤ 1 := fun l _ _ => by
        dsimp only [fg]
        by_cases h : syracIterOffset (halfMod3Pow m') l = w
        · simp only [h, ↓reduceIte]; exact trapezoidBSpline_mem_Icc hk_pos hΔ_pos _
        · simp only [h, ↓reduceIte]; norm_num
      have hsub_nn : 0 ≤ fineBSplineWeight k Δ Au m' w - ∑ l₂ ∈ Sf, (1 / 2 : ℝ) ^ l₂.sum * g ((l₂.sum : ℝ) - (m' : ℝ) * log2R 3 - Au) := by
        have h1 := sum_boundedLists_le_geomRealTupleExpect m' (tK_sum L) fg hfg_bd
        have h2 : ∑ l₂ ∈ Sf, (1 / 2 : ℝ) ^ l₂.sum * g ((l₂.sum : ℝ) - (m' : ℝ) * log2R 3 - Au) ≤
            ∑ l₂ ∈ boundedLists m' (tK_sum L), (1 / 2 : ℝ) ^ l₂.sum * fg l₂ := by
          have h3 : ∑ l₂ ∈ Sf, (1 / 2 : ℝ) ^ l₂.sum * g ((l₂.sum : ℝ) - (m' : ℝ) * log2R 3 - Au) =
              ∑ l₂ ∈ Sf, (1 / 2 : ℝ) ^ l₂.sum * fg l₂ :=
            Finset.sum_congr rfl fun l₂ hl₂ => by
              have ho := (Finset.mem_filter.mp hl₂).2.2; dsimp only [fg]; simp only [ho, ↓reduceIte]
          rw [h3]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun l _ _ => by
              dsimp only [fg]; split_ifs
              · exact mul_nonneg (by positivity) (trapezoidBSpline_mem_Icc hk_pos hΔ_pos _).1
              · simp
        change _ ≤ fineBSplineWeight k Δ Au m' w at h1; linarith
      rw [abs_of_nonneg hsub_nn]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : (0 : ℝ) < (m' : ℝ) + 1)) (by norm_num : (1 / 2 : ℝ) < 1)
      set K' := max K (tK_sum L)
      have hbl_g := abs_geomRealTupleExpect_sub_boundedLists m' K' fg hfg_bd
      have hsub_bl : Sf ⊆ (boundedLists m' K').filter (fun l => syracIterOffset (halfMod3Pow m') l = w) := fun l hl => by
        rcases Finset.mem_filter.mp hl with ⟨hbl, _, hoff⟩
        have hb := (boundedLists_mem_iff _ _ _).mp hbl
        exact Finset.mem_filter.mpr ⟨(boundedLists_mem_iff _ _ _).mpr ⟨hb.1,
          fun a ha => ⟨(hb.2 a ha).1, (hb.2 a ha).2.trans (le_max_right _ _)⟩⟩, hoff⟩
      have hsum_le : ∑ l ∈ (boundedLists m' K').filter (fun l => syracIterOffset (halfMod3Pow m') l = w),
            (1 / 2 : ℝ) ^ l.sum * g ((l.sum : ℝ) - (m' : ℝ) * log2R 3 - Au) -
          ∑ l ∈ Sf, (1 / 2 : ℝ) ^ l.sum * g ((l.sum : ℝ) - (m' : ℝ) * log2R 3 - Au) ≤
          ∑ l ∈ (boundedLists m' K').filter (fun l => syracIterOffset (halfMod3Pow m') l = w), (1 / 2 : ℝ) ^ l.sum -
          ∑ l ∈ Sf, (1 / 2 : ℝ) ^ l.sum := by
        rw [← Finset.sum_sdiff hsub_bl, ← Finset.sum_sdiff hsub_bl]
        have hle_diff : ∑ l ∈ ((boundedLists m' K').filter (fun l => syracIterOffset (halfMod3Pow m') l = w)) \ Sf,
              (1 / 2 : ℝ) ^ l.sum * g ((l.sum : ℝ) - (m' : ℝ) * log2R 3 - Au) ≤
            ∑ l ∈ ((boundedLists m' K').filter (fun l => syracIterOffset (halfMod3Pow m') l = w)) \ Sf, (1 / 2 : ℝ) ^ l.sum :=
          Finset.sum_le_sum fun l _ =>
            mul_le_of_le_one_right (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _) (trapezoidBSpline_mem_Icc hk_pos hΔ_pos _).2
        linarith
      have hdist_ge : ∑ l ∈ (boundedLists m' K').filter (fun l => syracIterOffset (halfMod3Pow m') l = w), (1 / 2 : ℝ) ^ l.sum ≤
          syracIterDist m' m' w := by
        rw [Finset.sum_filter]
        exact (Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring).le.trans
          (sum_boundedLists_le_geomRealTupleExpect m' K' _ fun _ _ _ => ind01_bd _)
      have hK_err : (m' : ℝ) * (1 / 2 : ℝ) ^ K' ≤ ε := by
        calc _ ≤ ((m' : ℝ) + 1) * (1 / 2 : ℝ) ^ K :=
              mul_le_mul (by linarith) (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)) (by positivity) (by positivity)
          _ ≤ ((m' : ℝ) + 1) * (ε / ((m' : ℝ) + 1)) := mul_le_mul_of_nonneg_left hK.le (by positivity)
          _ = ε := mul_div_cancel₀ _ (by positivity)
      have hbl_eq : ∑ l ∈ boundedLists m' K', (1 / 2 : ℝ) ^ l.sum * fg l =
          ∑ l ∈ (boundedLists m' K').filter (fun l => syracIterOffset (halfMod3Pow m') l = w),
            (1 / 2 : ℝ) ^ l.sum * g ((l.sum : ℝ) - (m' : ℝ) * log2R 3 - Au) := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ => by dsimp only [fg]; split_ifs <;> ring
      rw [hbl_eq] at hbl_g
      change |fineBSplineWeight k Δ Au m' w - _| ≤ _ at hbl_g
      dsimp only [baseErr]; linarith [(abs_le.mp hbl_g).2]
    have hsz := sum_z_l1_zmid_error_le_odd_c_A hc_odd hc3 hL_A hc_L hm_hi
      (fun u => baseErr ((mulOddCEquiv (c : ℤ) m' (by omega)).symm u)) (fun _ => ft.1 _)
    dsimp only at hsz
    rw [Equiv.sum_comp (mulOddCEquiv (c : ℤ) m' (by omega)).symm baseErr] at hsz
    exact (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun l₁ _ => mul_le_mul_of_nonneg_left (hpt_g z l₁) (by positivity)).trans
      (hsz.trans ((mul_le_mul_of_nonneg_left ft.2 (by positivity)).trans_eq (by ring)))
  have hsum_bd : ∑ z ∈ Finset.Icc 0 B, |SgFun c A B hc3 Y Δ z - SdFun c A B hc3 Y Δ z| ≤
      (M : ℝ) * (4 * (2 : ℝ) ^ tD_jump_A A L * (1 / 2 : ℝ) ^ ((2 * A + 24) * tt_log L)) := by
    have hpt_z : ∀ z ∈ Finset.Icc 0 B, |SgFun c A B hc3 Y Δ z - SdFun c A B hc3 Y Δ z| ≤
        ∑ m' ∈ Finset.Icc (k_c + 1) (M - k_c), ∑ l₁ ∈ GoodCoarseFinsetC_A c A B z hc3,
          ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * (have := neZero_three_pow m';
            |fineBSplineWeight k Δ (log2R (Y / (zMidOfC c L z l₁ : ℝ))) m'
                ((mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m'))) -
             ∑ l₂ ∈ InteriorFineListsA c A B m' (zMidOfC c L z l₁) hc3,
                (1 / 2 : ℝ) ^ l₂.sum * trapezoidBSpline k Δ ((l₂.sum : ℝ) - (m' : ℝ) * log2R 3 - log2R (Y / (zMidOfC c L z l₁ : ℝ)))|) := by
      intro z _
      dsimp only [SgFun, SdFun]; rw [← Finset.sum_sub_distrib]
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l₁ _ => by
        rw [← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m' _ => by
          have hfac : ∑ l₂ ∈ InteriorFineListsA c A B m' (zMidOfC c L z l₁) hc3,
                (3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ) * (1 / 2 : ℝ) ^ l₂.sum *
                  trapezoidBSpline k Δ ((l₂.sum : ℝ) - (m' : ℝ) * log2R 3 - log2R (Y / (zMidOfC c L z l₁ : ℝ))) =
              ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * ∑ l₂ ∈ InteriorFineListsA c A B m' (zMidOfC c L z l₁) hc3,
                (1 / 2 : ℝ) ^ l₂.sum * trapezoidBSpline k Δ ((l₂.sum : ℝ) - (m' : ℝ) * log2R 3 - log2R (Y / (zMidOfC c L z l₁ : ℝ))) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [hfac, ← mul_sub, abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]))).trans_eq Finset.sum_comm
    refine ((Finset.sum_le_sum hpt_z).trans_eq Finset.sum_comm).trans ?_
    exact ((Finset.sum_le_sum hm_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc (k_c + 1) (M - k_c)).card ≤ M)) (by positivity))
  have hML : (M : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast (by dsimp [M, tM_max]; have := Nat.mul_div_le L 33; omega : M ≤ L)
  have hpw : (2 : ℝ) ^ tD_jump_A A L * (1 / 2 : ℝ) ^ ((2 * A + 24) * tt_log L) = (1 / 2 : ℝ) ^ ((A + 4) * tt_log L) := by
    dsimp [tD_jump_A]
    rw [show (2 * A + 24) * tt_log L = (A + 20) * tt_log L + (A + 4) * tt_log L by ring, pow_add, ← mul_assoc,
      show (2 : ℝ) ^ ((A + 20) * tt_log L) * (1 / 2 : ℝ) ^ ((A + 20) * tt_log L) = 1 by rw [← mul_pow]; norm_num, one_mul]
  rw [show ∑ z ∈ Finset.Icc 0 B, |SgFun c A B hc3 Y Δ z / W - SdFun c A B hc3 Y Δ z / W| =
      (∑ z ∈ Finset.Icc 0 B, |SgFun c A B hc3 Y Δ z - SdFun c A B hc3 Y Δ z|) / W by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by rw [← sub_div, abs_div, abs_of_pos hW_pos]]
  refine ((div_le_div_of_nonneg_right hsum_bd hW_pos.le).trans (div_le_self (by positivity) hW_ge1)).trans ?_
  calc _ ≤ (L : ℝ) * (4 * (1 / 2 : ℝ) ^ ((A + 4) * tt_log L)) := by
            have hnn : 0 ≤ 4 * (1 / 2 : ℝ) ^ ((A + 4) * tt_log L) := by positivity
            have hrw : 4 * (2 : ℝ) ^ tD_jump_A A L * (1 / 2 : ℝ) ^ ((2 * A + 24) * tt_log L) =
                4 * (1 / 2 : ℝ) ^ ((A + 4) * tt_log L) := by rw [mul_assoc, hpw]
            rw [hrw]; exact mul_le_mul_of_nonneg_right hML hnn
    _ = 4 * ((L : ℝ) * (1 / 2 : ℝ) ^ tt_log L) * (1 / 2 : ℝ) ^ (3 * tt_log L) * (1 / 2 : ℝ) ^ (A * tt_log L) := by
            rw [show (A + 4) * tt_log L = tt_log L + 3 * tt_log L + A * tt_log L by ring, pow_add, pow_add]; ring
    _ ≤ 4 * 1 * 1 * (Real.log x) ^ (-(A : ℝ)) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (L_mul_half_pow_tt_log_le_one L) (by norm_num))
              (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) (by norm_num))
              (half_pow_A_le_log_pow_neg hx) (by positivity) (by norm_num)
    _ ≤ _ := by
            have h1 : (1 : ℝ) ≤ (8 : ℝ) ^ (A + 20) * (4 : ℝ) ^ A :=
              one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
            calc 4 * 1 * 1 * (Real.log x) ^ (-(A : ℝ))
                = 4 * (1 * (Real.log x) ^ (-(A : ℝ))) := by ring
              _ ≤ 8 * ((8 : ℝ) ^ (A + 20) * (4 : ℝ) ^ A * (Real.log x) ^ (-(A : ℝ))) :=
                  mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_right h1 hlogx_nn) (by positivity) (by norm_num)
              _ = _ := by ring
/-- Step 3: compact Fourier decoupling (`R = 1`) + unconditional twisted oscillation decay. -/
lemma bspline_step3_le {c A : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (hA : 1 ≤ A)
    {C_osc : ℝ} (hC_osc : 0 < C_osc)
    (hosc : ∀ (ξ : ℝ) (k₀ m' : ℕ), 1 ≤ k₀ → ∀ (hkm' : k₀ ≤ m'),
      ∑ w : ZMod (3 ^ m'), ‖syrTwistedDist m' ξ w -
        ((1 / 3 : ℂ) * twistedStepChar ξ) ^ (m' - k₀) * syrTwistedDist k₀ ξ (projMod3Pow m' k₀ hkm' w)‖ ≤
        C_osc * (k₀ : ℝ) ^ (-((2 * A + 26 : ℕ) : ℝ)))
    {x Y : ℝ} (hx : X0_stab_cA c A ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    let B := ⌊x⌋₊; let k := kBSplineOfA A; let p_deg := 2 * A + 26; let Δ := (α_stab - 1) * log2R Y
    let W := bsplineShellWeight k Y α_stab
    ∑ z ∈ Finset.Icc 0 B, |SdFun c A B hc3 Y Δ z / W - ScFun c A B hc3 Y Δ z / W| ≤
      (4 * (2 / Real.pi) * (400 * (k : ℝ)) ^ k + (C_osc / (80 * Real.pi)) * (201 : ℝ) ^ p_deg) *
        2 * (8 : ℝ) ^ (A + 20) * (4 : ℝ) ^ A * (Real.log x) ^ (-(A : ℝ)) := by
  intro B k p_deg Δ W
  set L := Nat.log 2 B; set k_c := tk_coarse L; set M := tM_max L
  obtain ⟨hL_A, hc_L⟩ := L_ge_L0_A_of_x hx
  have hL32 : 2 ^ 32 ≤ L := (A_scale_extra_facts hL_A).2.2.2.2.2
  have hsb := bspline_shell_delta_bounds hx hY_lo hY_hi
  have hW_ge1 : 1 ≤ W := hsb.2.2.2.2.1
  have hW_pos : 0 < W := by linarith
  have hk_pos : 1 ≤ k := by dsimp [k, kBSplineOfA]; omega
  have hkc_pos : 1 ≤ k_c := by dsimp [k_c, tk_coarse]; omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔ_pos : 0 < Δ := by
    have : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL32
    linarith [hsb.2.2.1]
  have h2D := two_pow_tD_jump_A_le (A := A) hL32
  have hinvL := inv_L_pow_le_log_pow_neg hx
  set E_inv := (2 / (Real.pi * (k : ℝ))) * (8 * (k : ℝ) / Δ) ^ k
  set E_m := 2 * E_inv + (Δ / (2 * Real.pi)) * C_osc * (k_c : ℝ) ^ (-(p_deg : ℝ))
  have hm_le : ∀ m' ∈ Finset.Icc (k_c + 1) (M - k_c),
      ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinsetC_A c A B z hc3,
        ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * (have := neZero_three_pow m'; have := neZero_three_pow k_c;
          |fineBSplineWeight k Δ (log2R (Y / (zMidOfC c L z l₁ : ℝ))) m'
              ((mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m'))) -
           (1 / (3 : ℝ) ^ (m' - k_c)) * coarseBSplineWeight k Δ (log2R (Y / (zMidOfC c L z l₁ : ℝ))) k_c m'
              ((mulOddCEquiv (c : ℤ) k_c (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ k_c)))|) ≤
      2 * (2 : ℝ) ^ tD_jump_A A L * E_m := by
    intro m' hm'
    have hkm : k_c ≤ m' := by have := (Finset.mem_Icc.mp hm').1; omega
    have hm_hi : m' ≤ M := by have := (Finset.mem_Icc.mp hm').2; omega
    have : NeZero (3 ^ m') := neZero_three_pow m'
    have : NeZero (3 ^ k_c) := neZero_three_pow k_c
    let baseErr : ZMod (3 ^ m') → ℝ := fun w =>
      E_inv * (syracIterDist m' m' w + (1 / (3 : ℝ) ^ (m' - k_c)) * syracIterDist k_c k_c (projMod3Pow m' k_c hkm w)) +
      (1 / (2 * Real.pi)) * ∫ ξ in (-1 : ℝ)..1, (Δ / 2) *
        ‖syrTwistedDist m' ξ w - ((1 / 3 : ℂ) * twistedStepChar ξ) ^ (m' - k_c) * syrTwistedDist k_c ξ (projMod3Pow m' k_c hkm w)‖
    have hbe_nn : ∀ w, 0 ≤ baseErr w := fun w => add_nonneg
      (mul_nonneg (by dsimp [E_inv]; positivity)
        (add_nonneg (syracIterDist_nonneg _ _ _) (mul_nonneg (by positivity) (syracIterDist_nonneg _ _ _))))
      (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => by positivity))
    have hbe_sum : ∑ w : ZMod (3 ^ m'), baseErr w ≤ E_m := by
      dsimp only [baseErr, E_m]
      have hcont_w : ∀ w : ZMod (3 ^ m'), Continuous (fun ξ : ℝ => (Δ / 2) *
          ‖syrTwistedDist m' ξ w - ((1 / 3 : ℂ) * twistedStepChar ξ) ^ (m' - k_c) *
            syrTwistedDist k_c ξ (projMod3Pow m' k_c hkm w)‖) := fun w =>
        continuous_const.mul (Continuous.norm
          ((cont_syrTwistedDist m' w).sub
            (((continuous_const.mul cont_twistedStepChar).pow _).mul
              (cont_syrTwistedDist k_c (projMod3Pow m' k_c hkm w)))))
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        syracIterDist_sum_eq_one m' m', sum_proj_fibre_real hkm (syracIterDist k_c k_c), syracIterDist_sum_eq_one k_c k_c,
        mul_one, show (1 / (3 : ℝ) ^ (m' - k_c)) * (3 : ℝ) ^ (m' - k_c) = 1 by field_simp, ← Finset.mul_sum,
        ← interval_integral_finset_sum Finset.univ
          (fun w ξ => (Δ / 2) * ‖syrTwistedDist m' ξ w - ((1 / 3 : ℂ) * twistedStepChar ξ) ^ (m' - k_c) *
            syrTwistedDist k_c ξ (projMod3Pow m' k_c hkm w)‖)
          (fun w _ => (hcont_w w).intervalIntegrable _ _)]
      have hi : ∫ ξ in (-1 : ℝ)..1, ∑ w : ZMod (3 ^ m'), (Δ / 2) *
            ‖syrTwistedDist m' ξ w - ((1 / 3 : ℂ) * twistedStepChar ξ) ^ (m' - k_c) *
              syrTwistedDist k_c ξ (projMod3Pow m' k_c hkm w)‖ ≤
          2 * ((Δ / 2) * (C_osc * (k_c : ℝ) ^ (-(p_deg : ℝ)))) := by
        let G : ZMod (3 ^ m') → ℝ → ℝ := fun w ξ => (Δ / 2) *
          ‖syrTwistedDist m' ξ w - ((1 / 3 : ℂ) * twistedStepChar ξ) ^ (m' - k_c) *
            syrTwistedDist k_c ξ (projMod3Pow m' k_c hkm w)‖
        have hcs : Continuous (fun ξ : ℝ => ∑ w : ZMod (3 ^ m'), G w ξ) :=
          Finset.induction_on Finset.univ continuous_const fun a s ha ih => by
            simp only [Finset.sum_insert ha]; exact (hcont_w a).add ih
        have hmo := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (-1 : ℝ) ≤ 1)
          (hcs.intervalIntegrable (-1) 1) (continuous_const.intervalIntegrable (-1) 1)
          (g := fun _ => (Δ / 2) * (C_osc * (k_c : ℝ) ^ (-(p_deg : ℝ)))) (fun ξ _ => by
            dsimp only [G]; rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (hosc ξ k_c m' hkc_pos hkm) (by positivity))
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmo; linarith
      have hscaled := mul_le_mul_of_nonneg_left hi (show 0 ≤ 1 / (2 * Real.pi) by positivity)
      have hcalc : 1 / (2 * Real.pi) * (2 * (Δ / 2 * (C_osc * (k_c : ℝ) ^ (-(p_deg : ℝ))))) =
          Δ / (2 * Real.pi) * C_osc * (k_c : ℝ) ^ (-(p_deg : ℝ)) := by field_simp [Real.pi_pos.ne']
      linarith
    have hsz := sum_z_l1_zmid_error_le_odd_c_A hc_odd hc3 hL_A hc_L hm_hi
      (fun u => baseErr ((mulOddCEquiv (c : ℤ) m' (by omega)).symm u)) (fun _ => hbe_nn _)
    change _ ≤ 2 * (2 : ℝ) ^ tD_jump_A A L * ∑ u : ZMod (3 ^ m'), baseErr ((mulOddCEquiv (c : ℤ) m' (by omega)).symm u) at hsz
    rw [Equiv.sum_comp (mulOddCEquiv (c : ℤ) m' (by omega)).symm baseErr] at hsz
    exact (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun l₁ _ => mul_le_mul_of_nonneg_left (by
      rw [← projMod3Pow_mulOddCEquiv_symm hc3 hkm (zMidOfC c L z l₁)]
      exact bspline_fourier_decoupling_pt hsb.1 hΔ_pos hkm _) (by positivity)).trans
      (hsz.trans (mul_le_mul_of_nonneg_left hbe_sum (by positivity)))
  have hsum_bd : ∑ z ∈ Finset.Icc 0 B, |SdFun c A B hc3 Y Δ z - ScFun c A B hc3 Y Δ z| ≤
      (M : ℝ) * (2 * (2 : ℝ) ^ tD_jump_A A L * E_m) := by
    have hpt_z : ∀ z ∈ Finset.Icc 0 B, |SdFun c A B hc3 Y Δ z - ScFun c A B hc3 Y Δ z| ≤
        ∑ m' ∈ Finset.Icc (k_c + 1) (M - k_c), ∑ l₁ ∈ GoodCoarseFinsetC_A c A B z hc3,
          ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * (have := neZero_three_pow m'; have := neZero_three_pow k_c;
            |fineBSplineWeight k Δ (log2R (Y / (zMidOfC c L z l₁ : ℝ))) m'
                ((mulOddCEquiv (c : ℤ) m' (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m'))) -
             (1 / (3 : ℝ) ^ (m' - k_c)) * coarseBSplineWeight k Δ (log2R (Y / (zMidOfC c L z l₁ : ℝ))) k_c m'
                ((mulOddCEquiv (c : ℤ) k_c (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ k_c)))|) := by
      intro z _
      dsimp only [SdFun, ScFun]; rw [← Finset.sum_sub_distrib]
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l₁ _ => by
        rw [← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m' hm' => by
          have hkm : k_c ≤ m' := by
            have hh := (Finset.mem_Icc.mp hm').1
            change tk_coarse L + 1 ≤ m' at hh; change tk_coarse L ≤ m'; omega
          have h3s : (3 : ℝ) ^ k_c / (zMidOfC c L z l₁ : ℝ) =
              ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * (1 / (3 : ℝ) ^ (m' - k_c)) := by
            have : (3 : ℝ) ^ m' = (3 : ℝ) ^ (m' - k_c) * (3 : ℝ) ^ k_c := by rw [← pow_add, Nat.sub_add_cancel hkm]
            rw [this]; field_simp
          rw [h3s, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]))).trans_eq Finset.sum_comm
    refine ((Finset.sum_le_sum hpt_z).trans_eq Finset.sum_comm).trans ?_
    exact ((Finset.sum_le_sum hm_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc (k_c + 1) (M - k_c)).card ≤ M))
        (by dsimp [E_m, E_inv]; positivity))
  have hE_m_bd : (M : ℝ) * E_m ≤
      (4 * (2 / Real.pi) * (400 * (k : ℝ)) ^ k + (C_osc / (80 * Real.pi)) * (201 : ℝ) ^ p_deg) *
        (L : ℝ) ^ (-((A + 20 : ℕ) : ℝ)) * (L : ℝ) ^ (-(A : ℝ)) := by
    have hML : (M : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by dsimp [M, tM_max]; have := Nat.mul_div_le L 33; omega : M ≤ L)
    have hΔ_lo : (L : ℝ) / 50 ≤ Δ := hsb.2.2.1
    have hΔ_hi : Δ ≤ (L : ℝ) / 40 := hsb.2.2.2.1
    have hE1 : 2 * E_inv ≤ 4 * (2 / Real.pi) * (400 * (k : ℝ)) ^ k * (L : ℝ) ^ (-(k : ℝ)) := by
      dsimp only [E_inv]
      have hfrac : 8 * (k : ℝ) / Δ ≤ 400 * (k : ℝ) / (L : ℝ) := (div_le_div₀ (by positivity) le_rfl (by positivity) hΔ_lo).trans_eq (by ring)
      calc 2 * (2 / (Real.pi * (k : ℝ)) * (8 * (k : ℝ) / Δ) ^ k)
          ≤ 2 * (2 / Real.pi * (400 * (k : ℝ) / (L : ℝ)) ^ k) := mul_le_mul_of_nonneg_left (mul_le_mul
            (div_le_div_of_nonneg_left (by norm_num) Real.pi_pos (le_mul_of_one_le_right Real.pi_pos.le (by exact_mod_cast hk_pos)))
            (pow_le_pow_left₀ (by positivity) hfrac k) (by positivity) (by positivity)) (by norm_num)
        _ ≤ _ := by
            rw [div_pow, Real.rpow_neg hL_pos.le, Real.rpow_natCast]
            have hnn : 0 ≤ (2 / Real.pi) * (400 * (k : ℝ)) ^ k * ((L : ℝ) ^ k)⁻¹ := by positivity
            calc 2 * (2 / Real.pi * ((400 * (k : ℝ)) ^ k / (L : ℝ) ^ k))
                = 2 * ((2 / Real.pi) * (400 * (k : ℝ)) ^ k * ((L : ℝ) ^ k)⁻¹) := by ring
              _ ≤ 4 * ((2 / Real.pi) * (400 * (k : ℝ)) ^ k * ((L : ℝ) ^ k)⁻¹) := by linarith
              _ = _ := by ring
    have hkc_p : (k_c : ℝ) ^ (-(p_deg : ℝ)) ≤ (201 : ℝ) ^ p_deg * (L : ℝ) ^ (-(p_deg : ℝ)) := by
      have hk_lt : L ≤ 201 * k_c := by
        have := Nat.lt_div_mul_add (by norm_num : 0 < 200) (a := L)
        have : 200 ≤ k_c := by dsimp [k_c, tk_coarse]; omega
        dsimp [k_c, tk_coarse] at this ⊢; omega
      have hLk : (L : ℝ) / 201 ≤ (k_c : ℝ) := (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (by linarith : L ≤ k_c * 201))
      exact (Real.rpow_le_rpow_of_nonpos (by positivity) hLk (neg_nonpos.mpr (Nat.cast_nonneg _))).trans_eq (by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num), neg_neg, mul_comm, Real.rpow_natCast])
    have hE2 : (Δ / (2 * Real.pi)) * C_osc * (k_c : ℝ) ^ (-(p_deg : ℝ)) ≤
        (C_osc / (80 * Real.pi)) * (201 : ℝ) ^ p_deg * (L : ℝ) ^ (1 - (p_deg : ℝ)) := by
      calc _ ≤ ((L : ℝ) / 40 / (2 * Real.pi)) * C_osc * ((201 : ℝ) ^ p_deg * (L : ℝ) ^ (-(p_deg : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hΔ_hi (by positivity)) hC_osc.le) hkc_p (by positivity) (by positivity)
        _ = (C_osc / (80 * Real.pi)) * (201 : ℝ) ^ p_deg * ((L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (-(p_deg : ℝ))) := by rw [Real.rpow_one]; ring
        _ = _ := by rw [← Real.rpow_add hL_pos]; ring_nf
    have hL1 : (L : ℝ) * (L : ℝ) ^ (-(k : ℝ)) ≤ (L : ℝ) ^ (-((A + 20 : ℕ) : ℝ)) * (L : ℝ) ^ (-(A : ℝ)) := by
      rw [← Real.rpow_add hL_pos]; conv_lhs => lhs; rw [← Real.rpow_one (L : ℝ)]
      rw [← Real.rpow_add hL_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ L)) (by dsimp [k, kBSplineOfA]; push_cast; linarith)
    have hL2 : (L : ℝ) * (L : ℝ) ^ (1 - (p_deg : ℝ)) ≤ (L : ℝ) ^ (-((A + 20 : ℕ) : ℝ)) * (L : ℝ) ^ (-(A : ℝ)) := by
      rw [← Real.rpow_add hL_pos]; conv_lhs => lhs; rw [← Real.rpow_one (L : ℝ)]
      rw [← Real.rpow_add hL_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ L)) (by dsimp [p_deg]; push_cast; linarith)
    calc (M : ℝ) * E_m
        ≤ (L : ℝ) * (4 * (2 / Real.pi) * (400 * (k : ℝ)) ^ k * (L : ℝ) ^ (-(k : ℝ)) +
            (C_osc / (80 * Real.pi)) * (201 : ℝ) ^ p_deg * (L : ℝ) ^ (1 - (p_deg : ℝ))) :=
          mul_le_mul hML (add_le_add hE1 hE2) (by dsimp [E_m, E_inv]; positivity) hL_pos.le
      _ = 4 * (2 / Real.pi) * (400 * (k : ℝ)) ^ k * ((L : ℝ) * (L : ℝ) ^ (-(k : ℝ))) +
            (C_osc / (80 * Real.pi)) * (201 : ℝ) ^ p_deg * ((L : ℝ) * (L : ℝ) ^ (1 - (p_deg : ℝ))) := by ring
      _ ≤ _ := by
          linarith [mul_le_mul_of_nonneg_left hL1 (by positivity : 0 ≤ 4 * (2 / Real.pi) * (400 * (k : ℝ)) ^ k),
            mul_le_mul_of_nonneg_left hL2 (by positivity : 0 ≤ (C_osc / (80 * Real.pi)) * (201 : ℝ) ^ p_deg)]
  rw [show ∑ z ∈ Finset.Icc 0 B, |SdFun c A B hc3 Y Δ z / W - ScFun c A B hc3 Y Δ z / W| =
      (∑ z ∈ Finset.Icc 0 B, |SdFun c A B hc3 Y Δ z - ScFun c A B hc3 Y Δ z|) / W by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by rw [← sub_div, abs_div, abs_of_pos hW_pos]]
  refine ((div_le_div_of_nonneg_right hsum_bd hW_pos.le).trans (div_le_self (by positivity) hW_ge1)).trans ?_
  have hcan : (2 : ℝ) ^ tD_jump_A A L * (L : ℝ) ^ (-((A + 20 : ℕ) : ℝ)) ≤ (8 : ℝ) ^ (A + 20) :=
    (mul_le_mul_of_nonneg_right h2D (by positivity)).trans_eq (by
      rw [mul_assoc, Real.rpow_neg hL_pos.le, Real.rpow_natCast, mul_inv_cancel₀ (pow_pos hL_pos _).ne', mul_one])
  calc _ = (2 * (2 : ℝ) ^ tD_jump_A A L) * ((M : ℝ) * E_m) := by ring
    _ ≤ (2 * (2 : ℝ) ^ tD_jump_A A L) *
          ((4 * (2 / Real.pi) * (400 * (k : ℝ)) ^ k + (C_osc / (80 * Real.pi)) * (201 : ℝ) ^ p_deg) *
            (L : ℝ) ^ (-((A + 20 : ℕ) : ℝ)) * (L : ℝ) ^ (-(A : ℝ))) :=
        mul_le_mul_of_nonneg_left hE_m_bd (by positivity)
    _ = (4 * (2 / Real.pi) * (400 * (k : ℝ)) ^ k + (C_osc / (80 * Real.pi)) * (201 : ℝ) ^ p_deg) * 2 *
          ((2 : ℝ) ^ tD_jump_A A L * (L : ℝ) ^ (-((A + 20 : ℕ) : ℝ))) * (L : ℝ) ^ (-(A : ℝ)) := by ring
    _ ≤ (4 * (2 / Real.pi) * (400 * (k : ℝ)) ^ k + (C_osc / (80 * Real.pi)) * (201 : ℝ) ^ p_deg) * 2 *
          (8 : ℝ) ^ (A + 20) * ((4 : ℝ) ^ A * (Real.log x) ^ (-(A : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcan (by positivity)) hinvL (by positivity) (by positivity)
    _ = _ := by ring
end
end PostTaoBridge.OddCBSplineSmoothedStabStepsBase
/- APAF Bioinformatics | OddCBSplineSmoothedStabStepsBase.lean | Approved | 2026-12-30 -/
