/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCBSplineSmoothedStabBase
import PostTaoBridge.OddCTier3CramerRationalBoundsBase

/-!
# Unconditional Arbitrary-`A` B-Spline-Smoothed First-Passage Recursion

Completes the B-spline-smoothed recursion from `OddCBSplineSmoothedStabBase`:
1. `pWinBSplineC_passOptC_identity`: exact first-passage conservation for `bsplineShellPMF`.
2. `odd_c_bspline_one_step_recursion`: one-step `O_A((log x)^(-A))` window recursion for
   `pWinBSplineC (kBSplineOfA A) c N0`.
3. `odd_c_bspline_iterated_window_bound`: geometric iteration via `represent_alpha_stab` with
   zero `c_B` loss.
4. `odd_c_arbitrary_A_recursion_uncond`: combines `pWinC_le_six_bspline` (top 4-plateau cover),
   `pWinBSplineC_le_four_pWinC`, and `pWinC_le_dyadic_blocks` (bottom) to prove
   `ArbitraryARecursionHyp c` unconditionally for every odd `c` with `3 ∤ c`.

Zero `MeasureTheory` in exported statements, zero `maxHeartbeats`, zero `sorry`, zero
`native_decide`. Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCBSplineSmoothedRecursionBase

open scoped BigOperators Classical
open Real
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCFirstPassageChernoffAndParamsBase
open PostTaoBridge.OddCShaikMazurTwoPieceStitchCore
open PostTaoBridge.OddCLogAveragingPassOptBase
open PostTaoBridge.OddCLogAveragingOddShellsAndBijectionCore
open PostTaoBridge.OddCFirstPassageStabilizationMainCore
open PostTaoBridge.OddCUnconditionalOneStepRecursionCore
open PostTaoBridge.OddCBSplineScaledChernoffAndCoverBase
open PostTaoBridge.OddCBSplineFourierDecouplingBase
open PostTaoBridge.OddCBSplineSmoothedStabBase
open PostTaoBridge.OddCTier3CramerRationalBoundsBase

noncomputable section

/-- Exact first-passage conservation identity for `bsplineShellPMF` whenever `N0 ≤ B`. -/
theorem pWinBSplineC_passOptC_identity (k c N0 B : ℕ) (hNB : N0 ≤ B) (Y : ℝ) :
    pWinBSplineC k c N0 Y =
      passDistC c B (bsplineShellPMF k Y α_stab) (oddShell Y α_stab) none +
      ∑ z ∈ Finset.Icc 0 B,
        if (∀ t : ℕ, N0 < (syrOddStepC c)^[t] z)
        then passDistC c B (bsplineShellPMF k Y α_stab) (oddShell Y α_stab) (some z) else 0 := by
  let S := oddShell Y α_stab; let μ := bsplineShellPMF k Y α_stab
  let bad : ℕ → Prop := fun z => ∀ t : ℕ, N0 < (syrOddStepC c)^[t] z
  have hpoint : ∀ n ∈ S, (if bad n then μ n else 0) =
      (if passOptC c B n = none then μ n else 0) +
      ∑ z ∈ Finset.Icc 0 B, if bad z then (if passOptC c B n = some z then μ n else 0) else 0 := by
    intro n _; cases hp : passOptC c B n with
    | none =>
      have hnb : bad n := fun t => by
        by_contra hle; exact ((passOptC_eq_none_iff c B n).mp hp) ⟨t, le_trans (not_lt.mp hle) hNB⟩
      simp [hnb]
    | some z =>
      have hz_mem : z ∈ Finset.Icc 0 B := Finset.mem_Icc.mpr ⟨Nat.zero_le _, passOptC_some_le hp⟩
      have hex : ∃ t : ℕ, (syrOddStepC c)^[t] n ≤ B := by
        unfold passOptC at hp; split_ifs at hp with h; exact h
      let τ := Nat.find hex
      have hz_eq : z = (syrOddStepC c)^[τ] n := by
        unfold passOptC at hp; simp only [hex, ↓reduceDIte, Option.some.injEq] at hp; exact hp.symm
      have hiff : bad n ↔ bad z :=
        ⟨fun hbn t => by rw [hz_eq, ← Function.iterate_add_apply]; exact hbn (t + τ),
         fun hbz t => by
           by_cases hlt : t < τ
           · exact lt_of_le_of_lt hNB (not_le.mp (Nat.find_min hex hlt))
           · rw [show (syrOddStepC c)^[t] n = (syrOddStepC c)^[t - τ] z by
               rw [hz_eq, ← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.not_lt.mp hlt)]]
             exact hbz (t - τ)⟩
      simp only [reduceCtorEq, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single z]
      · by_cases hbz : bad z <;> [simp [hbz, hiff.mpr hbz]; simp [hbz, show ¬ bad n from fun h => hbz (hiff.mp h)]]
      · intro z' _ hz'ne; by_cases hbz' : bad z' <;> simp [hbz', Ne.symm hz'ne]
      · intro hnot; exact absurd hz_mem hnot
  calc pWinBSplineC k c N0 Y = ∑ n ∈ S, (if bad n then μ n else 0) := by unfold pWinBSplineC; rw [Finset.sum_filter]
    _ = passDistC c B μ S none + ∑ z ∈ Finset.Icc 0 B, ∑ n ∈ S,
          if bad z then (if passOptC c B n = some z then μ n else 0) else 0 := by
        rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib]; congr 1; exact Finset.sum_comm
    _ = _ := by
        congr 1; refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hbz : bad z
        · change (∑ n ∈ S, if bad z then (if passOptC c B n = some z then μ n else 0) else 0) =
            if bad z then passDistC c B μ S (some z) else 0
          simp [hbz, passDistC]
        · change (∑ n ∈ S, if bad z then (if passOptC c B n = some z then μ n else 0) else 0) =
            if bad z then passDistC c B μ S (some z) else 0
          simp [hbz]

/-- One-step B-spline-smoothed window recursion with error `O_A((log x)^(-A))`. -/
theorem odd_c_bspline_one_step_recursion {c A : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hA : 1 ≤ A) :
    ∃ (Cs Xs : ℝ), 0 < Cs ∧ 4 ≤ Xs ∧ ∀ x : ℝ, Xs ≤ x → ∀ N0 : ℕ, 1 ≤ N0 → (N0 : ℝ) ≤ x →
      pWinBSplineC (kBSplineOfA A) c N0 (x ^ (α_stab ^ 2)) ≤
        pWinBSplineC (kBSplineOfA A) c N0 (x ^ α_stab) + Cs * (Real.log x) ^ (-(A : ℝ)) := by
  obtain ⟨C_A, X_A, hCA, hXA4, hstab⟩ := bspline_optTvDist_stab_uncond hc_odd hc3 hA
  refine ⟨C_A, X_A, hCA, hXA4, fun x hx N0 _hN0 hN0x => ?_⟩
  set B := ⌊x⌋₊; have hNB : N0 ≤ B := Nat.le_floor hN0x
  set k := kBSplineOfA A
  have hY2 := pWinBSplineC_passOptC_identity k c N0 B hNB (x ^ (α_stab ^ 2))
  have hY1 := pWinBSplineC_passOptC_identity k c N0 B hNB (x ^ α_stab)
  let P₁ := passDistC c B (bsplineShellPMF k (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab)
  let P₂ := passDistC c B (bsplineShellPMF k (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab)
  let bad : ℕ → Prop := fun z => ∀ t : ℕ, N0 < (syrOddStepC c)^[t] z
  have hsum_diff : (∑ z ∈ Finset.Icc 0 B, if bad z then P₂ (some z) else 0) -
      (∑ z ∈ Finset.Icc 0 B, if bad z then P₁ (some z) else 0) ≤
      ∑ z ∈ Finset.Icc 0 B, |P₁ (some z) - P₂ (some z)| := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun z _ => ?_
    by_cases hbz : bad z
    · simp only [hbz, ↓reduceIte]; rw [abs_sub_comm]; exact le_abs_self _
    · simp only [hbz, ↓reduceIte, sub_self]; exact abs_nonneg _
  have hnone_diff : P₂ none - P₁ none ≤ |P₁ none - P₂ none| := by rw [abs_sub_comm]; exact le_abs_self _
  have htv := (hstab x hx).2; unfold optTvDist at htv; linarith

/-- Geometric iteration of `odd_c_bspline_one_step_recursion` down to `[X1, X1^α_stab]`. -/
theorem odd_c_bspline_iterated_window_bound {c A : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hA : 1 ≤ A) :
    ∃ (Cs Xs : ℝ), 0 < Cs ∧ 4 ≤ Xs ∧
      let K_it : ℝ := 2 * Cs / (1 - α_stab ^ (-(A : ℝ)))
      0 < K_it ∧ ∀ (N0 : ℕ), 1 ≤ N0 → ∀ (X1 : ℝ), max Y_dom_stab Xs ≤ X1 → (N0 : ℝ) ≤ X1 →
        ∀ (Y : ℝ), X1 ^ α_stab ≤ Y →
          ∃ x1 : ℝ, X1 ≤ x1 ∧ x1 < X1 ^ α_stab ∧
            pWinBSplineC (kBSplineOfA A) c N0 Y ≤
              pWinBSplineC (kBSplineOfA A) c N0 (x1 ^ α_stab) + K_it * (Real.log X1) ^ (-(A : ℝ)) := by
  obtain ⟨Cs, Xs, hCs, hXs4, hstep⟩ := odd_c_bspline_one_step_recursion hc_odd hc3 hA
  have ha : 0 < α_stab := by norm_num [α_stab]
  have ha1 : 1 < α_stab := by norm_num [α_stab]
  set r : ℝ := α_stab ^ (-(A : ℝ))
  have hr0 : 0 < r := Real.rpow_pos_of_pos ha _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg ha1 (by exact_mod_cast (by omega : -(A : ℤ) < 0))
  let K_it : ℝ := 2 * Cs / (1 - r); have hKit : 0 < K_it := div_pos (by linarith) (by linarith)
  refine ⟨Cs, Xs, hCs, hXs4, hKit, fun N0 hN0 X1 hmax hN0X Y hY => ?_⟩
  have hX1_gt1 : 1 < X1 := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 4) (hXs4.trans ((le_max_right Y_dom_stab Xs).trans hmax))
  obtain ⟨J, x1, hx1lo, hx1hi, hYx⟩ := represent_alpha_stab X1 Y hX1_gt1 hY
  have hx1_gt1 : 1 < x1 := lt_of_lt_of_le hX1_gt1 hx1lo
  have hx1_pos : 0 < x1 := by linarith
  have hiter : ∀ j : ℕ, pWinBSplineC (kBSplineOfA A) c N0 (x1 ^ (α_stab ^ (j + 1))) ≤
      pWinBSplineC (kBSplineOfA A) c N0 (x1 ^ α_stab) +
        ∑ i ∈ Finset.range j, Cs * (Real.log (x1 ^ (α_stab ^ i))) ^ (-(A : ℝ)) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      set xj := x1 ^ (α_stab ^ j)
      have hxj : x1 ≤ xj := by simpa using Real.rpow_le_rpow_of_exponent_le hx1_gt1.le (one_le_pow₀ ha1.le (n := j))
      have hst := hstep xj ((le_trans (le_max_right Y_dom_stab Xs) (hmax.trans hx1lo)).trans hxj) N0 hN0 ((hN0X.trans hx1lo).trans hxj)
      rw [show xj ^ α_stab = x1 ^ (α_stab ^ (j + 1)) by dsimp only [xj]; rw [← Real.rpow_mul hx1_pos.le, pow_succ],
          show xj ^ (α_stab ^ 2) = x1 ^ (α_stab ^ (j + 2)) by dsimp only [xj]; rw [← Real.rpow_mul hx1_pos.le, pow_add]] at hst
      rw [Finset.sum_range_succ]; linarith
  have hlx1 : 0 < Real.log x1 := Real.log_pos hx1_gt1
  have hlX1 : 0 < Real.log X1 := Real.log_pos hX1_gt1
  have hsum_err : ∑ i ∈ Finset.range J, Cs * (Real.log (x1 ^ (α_stab ^ i))) ^ (-(A : ℝ)) ≤
      K_it * (Real.log x1) ^ (-(A : ℝ)) := by
    have hterm : ∀ i : ℕ, (Real.log (x1 ^ (α_stab ^ i))) ^ (-(A : ℝ)) =
        (Real.log x1) ^ (-(A : ℝ)) * r ^ i := fun i => by
      rw [Real.log_rpow hx1_pos, Real.mul_rpow (pow_nonneg ha.le i) hlx1.le, mul_comm]; congr 1
      dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, mul_comm (i : ℝ), Real.rpow_mul ha.le, Real.rpow_natCast]
    have hgeom : ∑ i ∈ Finset.range J, r ^ i ≤ 1 / (1 - r) := by
      rw [geom_sum_eq hr1.ne, show (r ^ J - 1) / (r - 1) = (1 - r ^ J) / (1 - r) by rw [← neg_div_neg_eq]; ring_nf]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0.le J]) (by linarith)
    calc _ = Cs * (Real.log x1) ^ (-(A : ℝ)) * ∑ i ∈ Finset.range J, r ^ i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hterm i]; ring
      _ ≤ Cs * (Real.log x1) ^ (-(A : ℝ)) * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hgeom (mul_nonneg hCs.le (Real.rpow_nonneg hlx1.le _))
      _ ≤ K_it * (Real.log x1) ^ (-(A : ℝ)) := by
          dsimp only [K_it]
          have hbase : 0 ≤ Cs * (Real.log x1) ^ (-(A : ℝ)) / (1 - r) :=
            div_nonneg (mul_nonneg hCs.le (Real.rpow_nonneg hlx1.le _)) (by linarith)
          linarith [show Cs * (Real.log x1) ^ (-(A : ℝ)) * (1 / (1 - r)) = Cs * (Real.log x1) ^ (-(A : ℝ)) / (1 - r) by ring,
            show 2 * Cs / (1 - r) * (Real.log x1) ^ (-(A : ℝ)) = 2 * (Cs * (Real.log x1) ^ (-(A : ℝ)) / (1 - r)) by ring]
  have hlog_mono : (Real.log x1) ^ (-(A : ℝ)) ≤ (Real.log X1) ^ (-(A : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hlX1 (Real.log_le_log (by linarith) hx1lo) (by exact_mod_cast (by omega : -(A : ℤ) ≤ 0))
  refine ⟨x1, hx1lo, hx1hi, ?_⟩
  rw [hYx]
  exact (hiter J).trans (add_le_add le_rfl (hsum_err.trans (mul_le_mul_of_nonneg_left hlog_mono hKit.le)))

/-- **Unconditional Arbitrary-`A` First-Passage Window Recursion (`ArbitraryARecursionHyp c`).**
Combines the 4-plateau cover `pWinC_le_six_bspline` (top), `odd_c_bspline_iterated_window_bound`,
`pWinBSplineC_le_four_pWinC` (bottom), and `pWinC_le_dyadic_blocks`. -/
theorem odd_c_arbitrary_A_recursion_uncond {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    ArbitraryARecursionHyp c := fun A hA => by
  obtain ⟨Cs, Xs, hCs, hXs4, hKit, hiter⟩ := odd_c_bspline_iterated_window_bound hc_odd hc3 hA
  set k := kBSplineOfA A
  set K_it : ℝ := 2 * Cs / (1 - α_stab ^ (-(A : ℝ)))
  let X_s : ℝ := max (max Y_dom_stab Xs) ((2 : ℝ) ^ (((1000 * k + 500 : ℕ) : ℝ)))
  let C_dom : ℝ := 6 * 4 * 4 * C_dom_stab
  let K1 : ℝ := 6 * 4 * K_it * (2 : ℝ) ^ A
  have hXs_ge : 4 ≤ X_s := hXs4.trans ((le_max_right Y_dom_stab Xs).trans (le_max_left _ _))
  have hK1_pos : 0 < K1 := by dsimp [K1]; positivity
  have hCd_pos : 0 < C_dom := by dsimp [C_dom]; linarith [C_dom_stab_pos]
  refine ⟨K1, X_s, C_dom, hK1_pos, hXs_ge, hCd_pos, fun N0 hN0 v hv hXs_v hN0_v y hy B hB => ?_⟩
  set X1 : ℝ := Real.exp v
  have hX1_gt1 : 1 < X1 := Real.one_lt_exp_iff.mpr hv
  have hX1_pos : 0 < X1 := Real.exp_pos v
  have hX1_200 : (2 : ℝ) ^ (200 : ℝ) ≤ X1 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast (by omega : 200 ≤ 1000 * k + 500))).trans
      ((le_max_right _ _).trans hXs_v)
  have hX1_le_a : X1 ≤ X1 ^ α_stab := by
    simpa using Real.rpow_le_rpow_of_exponent_le hX1_gt1.le (by norm_num [α_stab] : (1 : ℝ) ≤ α_stab)
  have hy_200 : (2 : ℝ) ^ (200 : ℝ) ≤ y := hX1_200.trans (hX1_le_a.trans hy)
  obtain ⟨hcov_bds, hcov_le⟩ := pWinC_le_six_bspline (k := k) (c := c) (N0 := N0) (by dsimp [k, kBSplineOfA]; omega) hy_200
  have hB_nn : 0 ≤ B := by
    have hℓ0 := hB (Nat.log 2 ⌊X1⌋₊) le_rfl (by
      have h1 : X1 ≤ X1 ^ (2 : ℝ) := by simpa using Real.rpow_le_rpow_of_exponent_le hX1_gt1.le (by norm_num : (1 : ℝ) ≤ 2)
      exact (Nat.log_mono_right ((Nat.floor_le_ceil _).trans (Nat.ceil_mono h1))).trans (Nat.le_add_right _ _))
    exact (eC_nonneg c N0 _).trans hℓ0
  have hk_of_ge : ∀ Z : ℝ, X1 ≤ Z → (k : ℝ) ≤ Z / 1000 := fun Z hXZ => by
    have h1 : (2 : ℝ) ^ (((1000 * k + 500 : ℕ) : ℝ)) ≤ Z := ((le_max_right _ _).trans hXs_v).trans hXZ
    have h2 : (1000 * k : ℝ) ≤ (2 : ℝ) ^ (1000 * k + 500) := by
      exact_mod_cast (by omega : 1000 * k ≤ 1000 * k + 500).trans (le_of_lt Nat.lt_two_pow_self)
    rw [Real.rpow_natCast] at h1; linarith
  have hdom_low : ∀ Z : ℝ, X1 ≤ Z → Z < X1 ^ (α_stab ^ 2) → pWinC c N0 Z ≤ C_dom_stab * B := fun Z hZ_lo hZ_hi => by
    have hZ_dom : Y_dom_stab ≤ Z := ((le_max_left Y_dom_stab Xs).trans (le_max_left _ _)).trans (hXs_v.trans hZ_lo)
    refine pWinC_le_dyadic_blocks hc_odd N0 hN0 Z hZ_dom B fun ℓ hℓ => ?_
    rcases Finset.mem_Icc.mp hℓ with ⟨hℓ_lo, hℓ_hi⟩
    refine hB ℓ ((Nat.log_mono_right ((Nat.floor_le_ceil _).trans (Nat.ceil_mono hZ_lo))).trans hℓ_lo) ?_
    have hZ_pow : Z ^ α_stab ≤ X1 ^ (2 : ℝ) := by
      have h1 : Z ^ α_stab ≤ (X1 ^ (α_stab ^ 2)) ^ α_stab := Real.rpow_le_rpow (by linarith) hZ_hi.le (by norm_num [α_stab])
      rw [← Real.rpow_mul hX1_pos.le] at h1
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hX1_gt1.le (by norm_num [α_stab]))
    exact (hℓ_hi.trans (Nat.log_mono_right (Nat.ceil_mono hZ_pow))).trans (Nat.le_add_right _ _)
  have hYj_le : ∀ j ∈ Finset.range 4,
      pWinBSplineC k c N0 (coverScale y j) ≤ 4 * C_dom_stab * B + K_it * v ^ (-(A : ℝ)) := fun j hj => by
    set Yj := coverScale y j
    have hYj_ge_X1 : X1 ≤ Yj := by
      have h1 : X1 ^ (α_stab * (99 / 100 : ℝ)) ≤ Yj := by
        rw [Real.rpow_mul hX1_pos.le]
        exact (Real.rpow_le_rpow (by positivity) hy (by norm_num)).trans (hcov_bds j hj).1
      have h2 : X1 ≤ X1 ^ (α_stab * (99 / 100 : ℝ)) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hX1_gt1.le (by norm_num [α_stab] : (1 : ℝ) ≤ α_stab * (99 / 100 : ℝ))
      exact h2.trans h1
    have hYj_200 : (2 : ℝ) ^ (200 : ℝ) ≤ Yj := hX1_200.trans hYj_ge_X1
    by_cases hcase : Yj < X1 ^ α_stab
    · have h1 := pWinBSplineC_le_four_pWinC (k := k) (c := c) (N0 := N0) (by dsimp [k, kBSplineOfA]; omega) hYj_200 (hk_of_ge Yj hYj_ge_X1)
      have h2 := hdom_low Yj hYj_ge_X1 (hcase.trans (Real.rpow_lt_rpow_of_exponent_lt hX1_gt1 (by norm_num [α_stab])))
      have h3 : 0 ≤ K_it * v ^ (-(A : ℝ)) := mul_nonneg hKit.le (Real.rpow_nonneg hv.le _)
      linarith
    · push Not at hcase
      obtain ⟨x1, hx1_lo, hx1_hi, hstep_it⟩ := hiter N0 hN0 X1 ((le_max_left _ _).trans hXs_v) hN0_v Yj hcase
      have hx1a_lo : X1 ≤ x1 ^ α_stab := hx1_lo.trans (by
        simpa using Real.rpow_le_rpow_of_exponent_le (hX1_gt1.le.trans hx1_lo) (by norm_num [α_stab] : (1 : ℝ) ≤ α_stab))
      have hx1a_hi : x1 ^ α_stab < X1 ^ (α_stab ^ 2) := by
        have h1 := Real.rpow_lt_rpow (by linarith) hx1_hi (by norm_num [α_stab] : (0 : ℝ) < α_stab)
        rwa [← Real.rpow_mul hX1_pos.le, ← sq] at h1
      have hx1a_200 : (2 : ℝ) ^ (200 : ℝ) ≤ x1 ^ α_stab := hX1_200.trans hx1a_lo
      have hbot := pWinBSplineC_le_four_pWinC (k := k) (c := c) (N0 := N0) (by dsimp [k, kBSplineOfA]; omega) hx1a_200 (hk_of_ge (x1 ^ α_stab) hx1a_lo)
      have hdom := hdom_low (x1 ^ α_stab) hx1a_lo hx1a_hi
      rw [Real.log_exp] at hstep_it; linarith
  have hsum_le : ∑ j ∈ Finset.range 4, pWinBSplineC k c N0 (coverScale y j) ≤
      4 * (4 * C_dom_stab * B + K_it * v ^ (-(A : ℝ))) :=
    (Finset.sum_le_sum hYj_le).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num)
  have h2A : (1 : ℝ) ≤ (2 : ℝ) ^ A := one_le_pow₀ (by norm_num)
  refine hcov_le.trans ((mul_le_mul_of_nonneg_left hsum_le (by norm_num)).trans ?_)
  dsimp [C_dom, K1]
  nlinarith [mul_nonneg hKit.le (Real.rpow_nonneg hv.le (-(A : ℝ)))]

end
end PostTaoBridge.OddCBSplineSmoothedRecursionBase
/- APAF Bioinformatics | OddCBSplineSmoothedRecursionBase.lean | Approved | 2026-12-30 -/
