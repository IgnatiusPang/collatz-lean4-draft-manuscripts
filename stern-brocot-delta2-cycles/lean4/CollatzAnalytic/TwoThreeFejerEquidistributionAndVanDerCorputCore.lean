/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.OpenAIInhomogeneousApproximationAndIrrationalRotationCore
import CollatzAnalytic.OpenAIComparatorExactCutoffERealExponentAndCurvePeriodCore

/-!
# `{2, 3}` Fejér-Smoothed Weyl Equidistribution & Van der Corput `L²` Shift Bound (`#468`)

Resolves Track 66F (`#462` quantitative discrepancy upgrade + clean-room Van der Corput shifts):
1. **Fejér-Smoothed Trigonometric Polynomial Birkhoff Discrepancy (`0` Premises, `O(N^{-1/11})`):**
   Expands the Cesàro-Birkhoff average `fejerBirkhoffAvg θ x H a N - a 0` into nonzero Fourier
   modes `oaiBirkhoffMode θ x m N`, couples with `#462`'s unconditional Wu `κ = 9` bound to obtain
   `‖fejerBirkhoffAvg θ₀ x H a N - a 0‖ ≤ (M_a * H^10 / c₉) / N`, and balances `1 / (H + 1)`
   at `H = ⌊N^{1/11}⌋` for the unconditional `O(N^{-1/11})` discrepancy rate (`θ₀ = log 2 / log 3`).
2. **Conditional `TwoThreeLogIrrationalityExponentTwo` Sharpening (`O(N^{-1/(3+ε)}) ≤ O(N^{-1/3+ε})`):**
   Converts `TwoThreeLogIrrationalityExponentTwo` into `c_ε / |m|^{1 + ε} ≤ distNearestInt (m θ₀)`
   and balances `H = ⌊N^{1/(3+ε)}⌋` to achieve power-saving `O(N^{-1/3 + ε})` discrepancy.
3. **Clean-Room `0`-Premise Van der Corput / Weyl-Shift `L²` Differencing Inequality:**
   For every sequence `f : ℕ → ℂ` and `1 ≤ H`, `1 ≤ N`, proves
   `H^2 ‖∑_{n < N} f n‖^2 ≤ (N + H) * (H ∑_{n < N} ‖f n‖^2 + 2 ∑_{1 ≤ d < H} (H - d) ‖∑_{n < N-d} f(n+d) star(f n)‖)`.
-/

namespace CollatzAnalytic.TwoThreeFejerEquidistributionAndVanDerCorputCore

open scoped BigOperators Classical
open CollatzAnalytic
open CollatzAnalytic.ConstantBandSliceExtinctionCore
open CollatzAnalytic.OpenAIExplicitABCTowerAndIrrationalLogRatioBridgeCore
open CollatzAnalytic.OpenAITwoThreeFlintHillsAndSharpHigherABCCore
open CollatzAnalytic.OpenAIInhomogeneousApproximationAndIrrationalRotationCore

/-! ## 1. Fejér-Smoothed Trigonometric Birkhoff Averages & `{2, 3}` Discrepancy -/

/-- Trigonometric polynomial of degree `H` evaluated at `y : ℝ`. -/
noncomputable def fejerTrigPoly (H : ℕ) (a : ℤ → ℂ) (y : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), a m * oaiExpChar ((m : ℝ) * y)

/-- `N`-step Birkhoff Cesàro average along `{x + n θ}` of a degree-`H` trigonometric polynomial. -/
noncomputable def fejerBirkhoffAvg (θ x : ℝ) (H : ℕ) (a : ℤ → ℂ) (N : ℕ) : ℂ :=
  (1 / (N : ℂ)) * ∑ n ∈ Finset.range N, fejerTrigPoly H a (x + (n : ℝ) * θ)

private lemma tfv_oaiExpChar_zero : oaiExpChar 0 = 1 := by
  unfold oaiExpChar
  simp

private lemma tfv_birkhoff_mode_zero (θ x : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    oaiBirkhoffMode θ x 0 N = 1 := by
  unfold oaiBirkhoffMode
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Int.cast_zero, zero_mul, tfv_oaiExpChar_zero, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, one_div]
  exact inv_mul_cancel₀ hN0

/-- Exact `0`-premise mode expansion subtracting the constant Fourier coefficient `a 0`. -/
theorem tfv_fejerBirkhoffAvg_sub_zero_mode (θ x : ℝ) (H : ℕ) (a : ℤ → ℂ) {N : ℕ}
    (hN : 1 ≤ N) :
    fejerBirkhoffAvg θ x H a N - a 0 =
      ∑ m ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0, a m * oaiBirkhoffMode θ x m N := by
  unfold fejerBirkhoffAvg fejerTrigPoly
  have hswap :
      (1 / (N : ℂ)) *
          ∑ n ∈ Finset.range N, ∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
            a m * oaiExpChar ((m : ℝ) * (x + (n : ℝ) * θ)) =
        ∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), a m * oaiBirkhoffMode θ x m N := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold oaiBirkhoffMode
    rw [← Finset.mul_sum]
    ring
  have hmem0 : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [hswap, ← Finset.add_sum_erase (Finset.Icc (-(H : ℤ)) (H : ℤ))
    (fun m => a m * oaiBirkhoffMode θ x m N) hmem0, tfv_birkhoff_mode_zero θ x hN, mul_one]
  ring

private lemma tfv_card_Icc_erase_zero (H : ℕ) :
    ((Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0).card = 2 * H := by
  have hmem0 : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [Finset.card_erase_of_mem hmem0, Int.card_Icc]
  have hsub : H + 1 - -(H : ℤ) = (2 * H + 1 : ℤ) := by ring
  omega

/-- Generic mode-sum norm bound whenever `distNearestInt (m θ) ≥ c / |m|^μ` (`μ ≥ 0`). -/
private theorem tfv_fejer_mode_sum_bound_of_power_repulsion {θ c μ : ℝ}
    (hθ : Irrational θ) (hc : 0 < c) (hμ : 0 ≤ μ)
    (hdist : ∀ m : ℤ, m ≠ 0 → c / |(m : ℝ)| ^ μ ≤ distNearestInt ((m : ℝ) * θ))
    (x : ℝ) {H N : ℕ} (hN : 1 ≤ N) {a : ℤ → ℂ} {M_a : ℝ} (hM_nn : 0 ≤ M_a)
    (ha : ∀ m ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0, ‖a m‖ ≤ M_a) :
    ‖fejerBirkhoffAvg θ x H a N - a 0‖ ≤
      (M_a * (H : ℝ) ^ (1 + μ) / c) / (N : ℝ) := by
  rw [tfv_fejerBirkhoffAvg_sub_zero_mode θ x H a hN]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmode : ∀ m ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0,
      ‖a m * oaiBirkhoffMode θ x m N‖ ≤ M_a * (((H : ℝ) ^ μ / (2 * c)) / (N : ℝ)) := by
    intro m hm
    have hm_ne : m ≠ 0 := (Finset.mem_erase.mp hm).1
    have hm_icc := Finset.mem_Icc.mp (Finset.mem_erase.mp hm).2
    have hdm := hdist m hm_ne
    have hb := oai_irrationalRotation_birkhoff_mode_bound hθ x hm_ne hN
    have hm_pos : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm_ne)
    have hH_ge : |(m : ℝ)| ≤ (H : ℝ) := by
      have habsI : m.natAbs ≤ H := by omega
      have hcast : |(m : ℝ)| = (m.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hcast]
      exact_mod_cast habsI
    have hpow_le : |(m : ℝ)| ^ μ ≤ (H : ℝ) ^ μ := Real.rpow_le_rpow hm_pos.le hH_ge hμ
    have hrec : 1 / (2 * (N : ℝ) * distNearestInt ((m : ℝ) * θ)) ≤
        ((H : ℝ) ^ μ / (2 * c)) / (N : ℝ) := by
      have hdiv_le : c / (H : ℝ) ^ μ ≤ c / |(m : ℝ)| ^ μ := by
        rcases eq_or_lt_of_le (Nat.cast_nonneg H : (0 : ℝ) ≤ (H : ℝ)) with hH0 | _hH_pos
        · exfalso; linarith
        · have hmμ : 0 < |(m : ℝ)| ^ μ := Real.rpow_pos_of_pos hm_pos μ
          exact div_le_div_of_nonneg_left hc.le hmμ hpow_le
      have hden_pos : 0 < 2 * (N : ℝ) * (c / (H : ℝ) ^ μ) := by
        have hH_pos : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le hm_pos hH_ge
        have hHμ : 0 < (H : ℝ) ^ μ := Real.rpow_pos_of_pos hH_pos μ
        positivity
      have hden_le : 2 * (N : ℝ) * (c / (H : ℝ) ^ μ) ≤
          2 * (N : ℝ) * distNearestInt ((m : ℝ) * θ) :=
        mul_le_mul_of_nonneg_left (hdiv_le.trans hdm) (by positivity)
      have hinv := one_div_le_one_div_of_le hden_pos hden_le
      have hH_pos : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le hm_pos hH_ge
      have heq : 1 / (2 * (N : ℝ) * (c / (H : ℝ) ^ μ)) =
          ((H : ℝ) ^ μ / (2 * c)) / (N : ℝ) := by
        have hHμ : (H : ℝ) ^ μ ≠ 0 := (Real.rpow_pos_of_pos hH_pos μ).ne'
        field_simp [hN_pos.ne', hc.ne', hHμ]
      rwa [heq] at hinv
    have hbm := (hb.1.trans hb.2).trans hrec
    rw [norm_mul]
    exact mul_le_mul (ha m hm) hbm (norm_nonneg _) hM_nn
  calc ‖∑ m ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0, a m * oaiBirkhoffMode θ x m N‖
      ≤ ∑ m ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0, ‖a m * oaiBirkhoffMode θ x m N‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _m ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0,
          M_a * (((H : ℝ) ^ μ / (2 * c)) / (N : ℝ)) := Finset.sum_le_sum hmode
    _ = ((2 * H : ℕ) : ℝ) * (M_a * (((H : ℝ) ^ μ / (2 * c)) / (N : ℝ))) := by
          rw [Finset.sum_const, tfv_card_Icc_erase_zero H, nsmul_eq_mul]
    _ = (M_a * (H : ℝ) ^ (1 + μ) / c) / (N : ℝ) := by
          rcases Nat.eq_zero_or_pos H with rfl | hH_pos
          · have h1μ : (1 + μ : ℝ) ≠ 0 := by linarith
            simp [h1μ]
          · have hHR_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH_pos
            rw [Real.rpow_add hHR_pos, Real.rpow_one]
            push_cast
            field_simp [hc.ne', hN_pos.ne']

/-- **Unconditional `0`-Premise `O(N^{-1/11})` `{2, 3}` Fejér-Weyl Discrepancy Bound:**
There exists an explicit constant `C > 0` such that for all `N ≥ 1`, taking `H = ⌊N^{1/11}⌋`,
both the Fejér truncation `1 / (H + 1)` and the Birkhoff tail `‖fejerBirkhoffAvg θ₀ x H a N - a 0‖`
for any trigonometric coefficients `‖a m‖ ≤ 1` combine into `≤ C * N^{-1/11}`. -/
theorem tfv_unconditional_fejer_weyl_one_eleventh :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 1 ≤ N →
        let H := Nat.floor ((N : ℝ) ^ (1 / 11 : ℝ))
        1 ≤ H ∧
        ∀ (x : ℝ) (a : ℤ → ℂ), (∀ m : ℤ, m ≠ 0 → ‖a m‖ ≤ 1) →
          (1 : ℝ) / ((H : ℝ) + 1) +
            ‖fejerBirkhoffAvg (Real.log 2 / Real.log 3) x H a N - a 0‖ ≤
              C * (N : ℝ) ^ (-(1 / 11 : ℝ)) := by
  obtain ⟨c₉, hc₉, hwu⟩ := wu_kappa9_distNearestInt_lower
  refine ⟨1 + 1 / c₉, by positivity, fun N hN => ?_⟩
  intro H
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 11 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hH_pos : 1 ≤ H := Nat.succ_le_of_lt (Nat.floor_pos.mpr hpow_ge1)
  refine ⟨hH_pos, fun x a ha => ?_⟩
  have hdist : ∀ m : ℤ, m ≠ 0 →
      c₉ / |(m : ℝ)| ^ (9 : ℝ) ≤ distNearestInt ((m : ℝ) * (Real.log 2 / Real.log 3)) := by
    intro m hm
    have hw := hwu m.natAbs (Int.natAbs_pos.mpr hm)
    rcases Int.natAbs_eq m with hpos | hneg
    · have hm_eq : (m : ℝ) = (m.natAbs : ℝ) :=
        (congrArg (Int.cast : ℤ → ℝ) hpos).trans (Int.cast_natCast _)
      have habs : |(m : ℝ)| = (m.natAbs : ℝ) := by
        rw [hm_eq, abs_of_nonneg (Nat.cast_nonneg _)]
      rw [habs, hm_eq]
      simpa using hw
    · have hm_eq : (m : ℝ) = -((m.natAbs : ℝ)) := by
        calc (m : ℝ) = ((-(m.natAbs : ℤ) : ℤ) : ℝ) := congrArg (Int.cast : ℤ → ℝ) hneg
          _ = -((m.natAbs : ℝ)) := by simp
      have habs : |(m : ℝ)| = (m.natAbs : ℝ) := by
        rw [hm_eq, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      rw [habs, hm_eq, neg_mul, distNearestInt_neg]
      simpa using hw
  have hmode := tfv_fejer_mode_sum_bound_of_power_repulsion irrational_log_two_div_log_three hc₉
    (by norm_num : (0 : ℝ) ≤ 9) hdist x (H := H) hN (by norm_num : (0 : ℝ) ≤ 1)
    (fun m hm => ha m (Finset.mem_erase.mp hm).1)
  have hHR_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH_pos
  have hH_le : (H : ℝ) ≤ (N : ℝ) ^ (1 / 11 : ℝ) := Nat.floor_le (by positivity)
  have hH1_ge : (N : ℝ) ^ (1 / 11 : ℝ) < (H : ℝ) + 1 := Nat.lt_floor_add_one _
  have htrunc : (1 : ℝ) / ((H : ℝ) + 1) ≤ (N : ℝ) ^ (-(1 / 11 : ℝ)) := by
    rw [Real.rpow_neg hN_pos.le, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hH1_ge.le
  have htail : (1 * (H : ℝ) ^ (1 + 9 : ℝ) / c₉) / (N : ℝ) ≤
      (1 / c₉) * (N : ℝ) ^ (-(1 / 11 : ℝ)) := by
    have hpow10 : (H : ℝ) ^ (1 + 9 : ℝ) ≤ ((N : ℝ) ^ (1 / 11 : ℝ)) ^ (10 : ℝ) := by
      rw [show (1 + 9 : ℝ) = 10 by norm_num]
      exact Real.rpow_le_rpow hHR_pos.le hH_le (by norm_num)
    have hN_mul : ((N : ℝ) ^ (1 / 11 : ℝ)) ^ (10 : ℝ) / (N : ℝ) = (N : ℝ) ^ (-(1 / 11 : ℝ)) := by
      rw [← Real.rpow_mul hN_pos.le, div_eq_mul_inv, ← Real.rpow_neg_one (N : ℝ),
        ← Real.rpow_add hN_pos]
      ring_nf
    calc (1 * (H : ℝ) ^ (1 + 9 : ℝ) / c₉) / (N : ℝ)
        = (1 / c₉) * ((H : ℝ) ^ (1 + 9 : ℝ) / (N : ℝ)) := by ring
      _ ≤ (1 / c₉) * (((N : ℝ) ^ (1 / 11 : ℝ)) ^ (10 : ℝ) / (N : ℝ)) := by
          gcongr
      _ = (1 / c₉) * (N : ℝ) ^ (-(1 / 11 : ℝ)) := by rw [hN_mul]
  calc (1 : ℝ) / ((H : ℝ) + 1) +
        ‖fejerBirkhoffAvg (Real.log 2 / Real.log 3) x H a N - a 0‖
      ≤ (N : ℝ) ^ (-(1 / 11 : ℝ)) + (1 / c₉) * (N : ℝ) ^ (-(1 / 11 : ℝ)) :=
          add_le_add htrunc (hmode.trans htail)
    _ = (1 + 1 / c₉) * (N : ℝ) ^ (-(1 / 11 : ℝ)) := by ring

/-- **Conditional `TwoThreeLogIrrationalityExponentTwo` Sharpening (`O(N^{-1/(3+ε)}) ≤ O(N^{-1/3+ε})`):**
Under OpenAI Family 382's `TwoThreeLogIrrationalityExponentTwo`, for every `ε > 0` there exists `C_ε > 0`
such that balancing at `H = ⌊N^{1/(3+ε)}⌋` yields `O(N^{-1/(3+ε)}) ≤ O(N^{-1/3+ε})` discrepancy. -/
theorem tfv_conditional_fejer_weyl_one_third_plus_eps
    (hmu : TwoThreeLogIrrationalityExponentTwo) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_ε : ℝ, 0 < C_ε ∧
      ∀ (N : ℕ), 1 ≤ N →
        let H := Nat.floor ((N : ℝ) ^ (1 / (3 + ε)))
        1 ≤ H ∧
        ∀ (x : ℝ) (a : ℤ → ℂ), (∀ m : ℤ, m ≠ 0 → ‖a m‖ ≤ 1) →
          (1 : ℝ) / ((H : ℝ) + 1) +
            ‖fejerBirkhoffAvg (Real.log 2 / Real.log 3) x H a N - a 0‖ ≤
              C_ε * (N : ℝ) ^ (-(1 / 3 : ℝ) + ε) := by
  obtain ⟨C, hC_pos, hbd⟩ := hmu ε hε
  let θ : ℝ := Real.log 2 / Real.log 3
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog2_lt3 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  let c_ε : ℝ := 1 / (Real.log 3 * C)
  have hc_pos : 0 < c_ε := by positivity
  refine ⟨1 + 1 / c_ε, by positivity, fun N hN => ?_⟩
  intro H
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / (3 + ε)) :=
    Real.one_le_rpow hN1 (by positivity)
  have hH_pos : 1 ≤ H := Nat.succ_le_of_lt (Nat.floor_pos.mpr hpow_ge1)
  refine ⟨hH_pos, fun x a ha => ?_⟩
  have hdist : ∀ m : ℤ, m ≠ 0 → c_ε / |(m : ℝ)| ^ (1 + ε) ≤ distNearestInt ((m : ℝ) * θ) := by
    intro m hm
    let P : ℕ := m.natAbs
    have hP1 : 1 ≤ P := Int.natAbs_pos.mpr hm
    let y : ℝ := (P : ℝ) * θ
    let k : ℤ := round y
    have hy_pos : 0 < y := by
      dsimp [y, θ]
      have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP1
      positivity
    have hy_lt : y < (P : ℝ) := by
      dsimp [y, θ]
      have hθ_lt : Real.log 2 / Real.log 3 < 1 := (div_lt_one hlog3_pos).mpr hlog2_lt3
      have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP1
      exact (mul_lt_mul_of_pos_left hθ_lt hP_pos).trans_eq (mul_one _)
    have hround_abs : |y - (k : ℝ)| ≤ 1 / 2 := abs_sub_round y
    have hk_bounds := abs_le.mp hround_abs
    have hk_nn : 0 ≤ k := by
      by_contra hneg
      have hk1 : k ≤ -1 := by omega
      have hk1R : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
      linarith [hk_bounds.2, hy_pos]
    have hk_le_P : k ≤ (P : ℤ) := by
      by_contra hgt
      have hkP1 : (P : ℤ) + 1 ≤ k := by omega
      have hkP1R : (P : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkP1
      linarith [hk_bounds.1, hy_lt]
    let q : ℕ := k.toNat
    have hq_cast : (q : ℤ) = k := Int.toNat_of_nonneg hk_nn
    have hq_le : q ≤ P := by omega
    have habc := hbd P q hP1 hq_le
    have hqR : (q : ℝ) = (k : ℝ) := by exact_mod_cast hq_cast
    have hdist_P : c_ε / (P : ℝ) ^ (1 + ε) ≤ distNearestInt y := by
      unfold distNearestInt
      have hround_eq : (y - (k : ℝ)) = ((P : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3) / Real.log 3 := by
        dsimp [y, θ]
        rw [hqR]
        field_simp [hlog3_pos.ne']
      rw [hround_eq, abs_div, abs_of_pos hlog3_pos]
      have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP1
      have hden_pos : 0 < (P : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hP_pos (1 + ε)
      rw [div_le_div_iff₀ hden_pos hlog3_pos]
      have hdivC : 1 / C ≤ |(P : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3| * (P : ℝ) ^ (1 + ε) := by
        have h1 : (1 : ℝ) ≤
            (|(P : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3| * (P : ℝ) ^ (1 + ε)) * C := by
          linarith only [habc]
        exact (div_le_iff₀ hC_pos).mpr h1
      have heq : c_ε * Real.log 3 = 1 / C := by
        dsimp [c_ε]
        field_simp [hlog3_pos.ne', hC_pos.ne']
      calc c_ε * Real.log 3
          = 1 / C := heq
        _ ≤ |(P : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3| * (P : ℝ) ^ (1 + ε) := hdivC
    rcases Int.natAbs_eq m with hpos | hneg
    · have hm_eq : (m : ℝ) = (P : ℝ) :=
        (congrArg (Int.cast : ℤ → ℝ) hpos).trans (Int.cast_natCast _)
      have habs : |(m : ℝ)| = (P : ℝ) := by rw [hm_eq, abs_of_nonneg (Nat.cast_nonneg _)]
      rw [habs, hm_eq]
      exact hdist_P
    · have hm_eq : (m : ℝ) = -(P : ℝ) := by
        calc (m : ℝ) = ((-(P : ℤ) : ℤ) : ℝ) := congrArg (Int.cast : ℤ → ℝ) hneg
          _ = -(P : ℝ) := by simp
      have habs : |(m : ℝ)| = (P : ℝ) := by rw [hm_eq, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      rw [habs, hm_eq, neg_mul, distNearestInt_neg]
      exact hdist_P
  have hmode := tfv_fejer_mode_sum_bound_of_power_repulsion irrational_log_two_div_log_three hc_pos
    (by linarith) hdist x (H := H) hN (by norm_num : (0 : ℝ) ≤ 1)
    (fun m hm => ha m (Finset.mem_erase.mp hm).1)
  have hHR_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH_pos
  have hH_le : (H : ℝ) ≤ (N : ℝ) ^ (1 / (3 + ε)) := Nat.floor_le (by positivity)
  have hH1_ge : (N : ℝ) ^ (1 / (3 + ε)) < (H : ℝ) + 1 := Nat.lt_floor_add_one _
  have htrunc : (1 : ℝ) / ((H : ℝ) + 1) ≤ (N : ℝ) ^ (-(1 / (3 + ε))) := by
    rw [Real.rpow_neg hN_pos.le, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hH1_ge.le
  have htail : (1 * (H : ℝ) ^ (1 + (1 + ε)) / c_ε) / (N : ℝ) ≤
      (1 / c_ε) * (N : ℝ) ^ (-(1 / (3 + ε))) := by
    have hpow2 : (H : ℝ) ^ (1 + (1 + ε)) ≤ ((N : ℝ) ^ (1 / (3 + ε))) ^ (2 + ε) := by
      rw [show (1 + (1 + ε) : ℝ) = 2 + ε by ring]
      exact Real.rpow_le_rpow hHR_pos.le hH_le (by linarith)
    have hN_mul : ((N : ℝ) ^ (1 / (3 + ε))) ^ (2 + ε) / (N : ℝ) =
        (N : ℝ) ^ (-(1 / (3 + ε))) := by
      rw [← Real.rpow_mul hN_pos.le, div_eq_mul_inv, ← Real.rpow_neg_one (N : ℝ),
        ← Real.rpow_add hN_pos]
      congr 1
      have h3ε : (3 + ε : ℝ) ≠ 0 := by linarith
      field_simp [h3ε]
      ring
    calc (1 * (H : ℝ) ^ (1 + (1 + ε)) / c_ε) / (N : ℝ)
        = (1 / c_ε) * ((H : ℝ) ^ (1 + (1 + ε)) / (N : ℝ)) := by ring
      _ ≤ (1 / c_ε) * (((N : ℝ) ^ (1 / (3 + ε))) ^ (2 + ε) / (N : ℝ)) := by gcongr
      _ = (1 / c_ε) * (N : ℝ) ^ (-(1 / (3 + ε))) := by rw [hN_mul]
  have hexp_le : -(1 / (3 + ε)) ≤ -(1 / 3 : ℝ) + ε := by
    have h3ε : (0 : ℝ) < 3 + ε := by linarith
    have hdiff : -(1 / 3 : ℝ) + ε - (-(1 / (3 + ε))) = ε * (3 * (3 + ε) - 1) / (3 * (3 + ε)) := by
      field_simp [h3ε.ne']
      ring
    have hpos : 0 ≤ ε * (3 * (3 + ε) - 1) / (3 * (3 + ε)) := by
      have h9 : 0 ≤ 3 * (3 + ε) - 1 := by linarith
      positivity
    linarith
  have hrpow_cmp : (N : ℝ) ^ (-(1 / (3 + ε))) ≤ (N : ℝ) ^ (-(1 / 3 : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hN1 hexp_le
  have hcomb : (1 : ℝ) / ((H : ℝ) + 1) +
      ‖fejerBirkhoffAvg (Real.log 2 / Real.log 3) x H a N - a 0‖ ≤
        (1 + 1 / c_ε) * (N : ℝ) ^ (-(1 / (3 + ε))) := by
    calc (1 : ℝ) / ((H : ℝ) + 1) +
          ‖fejerBirkhoffAvg (Real.log 2 / Real.log 3) x H a N - a 0‖
        ≤ (N : ℝ) ^ (-(1 / (3 + ε))) + (1 / c_ε) * (N : ℝ) ^ (-(1 / (3 + ε))) :=
            add_le_add htrunc (hmode.trans htail)
      _ = (1 + 1 / c_ε) * (N : ℝ) ^ (-(1 / (3 + ε))) := by ring
  exact hcomb.trans (mul_le_mul_of_nonneg_left hrpow_cmp (by positivity))

/-! ## 2. Clean-Room `0`-Premise Van der Corput / Weyl-Shift `L²` Differencing Inequality -/

private def tfvShiftWin (f : ℕ → ℂ) (N k h : ℕ) : ℂ :=
  if h ≤ k ∧ k - h < N then f (k - h) else 0

private lemma tfv_sum_shiftWin (f : ℕ → ℂ) {N H h : ℕ} (hh : h < H) :
    ∑ k ∈ Finset.range (N + H), tfvShiftWin f N k h = ∑ n ∈ Finset.range N, f n := by
  have h1 : ∀ k : ℕ,
      tfvShiftWin f N k h = if k ∈ Finset.Ico h (N + h) then f (k - h) else 0 := by
    intro k
    unfold tfvShiftWin
    by_cases hk1 : h ≤ k <;> by_cases hk2 : k - h < N <;> simp [Finset.mem_Ico, hk1, hk2] <;> omega
  have hfilter : (Finset.range (N + H)).filter (fun k => k ∈ Finset.Ico h (N + h)) =
      Finset.Ico h (N + h) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [Finset.sum_congr rfl fun k _ => h1 k, ← Finset.sum_filter, hfilter]
  refine Finset.sum_bij (fun k _ => k - h) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Ico] at hk
    exact Finset.mem_range.mpr (by omega)
  · intro k1 hk1 k2 hk2 heq
    rw [Finset.mem_Ico] at hk1 hk2
    omega
  · intro n hn
    rw [Finset.mem_range] at hn
    exact ⟨n + h, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k _; rfl

private lemma tfv_shift_diag_sum (f : ℕ → ℂ) {N H h : ℕ} (hh : h < H) :
    (∑ k ∈ Finset.range (N + H), tfvShiftWin f N k h * star (tfvShiftWin f N k h)).re =
      ∑ n ∈ Finset.range N, ‖f n‖ ^ 2 := by
  have hpt : ∀ k : ℕ, tfvShiftWin f N k h * star (tfvShiftWin f N k h) =
      if k ∈ Finset.Ico h (N + h) then ((‖f (k - h)‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro k
    unfold tfvShiftWin
    by_cases hk1 : h ≤ k <;> by_cases hk2 : k - h < N
    · have hkI : k ∈ Finset.Ico h (N + h) := Finset.mem_Ico.mpr ⟨hk1, by omega⟩
      simp [hk1, hk2, hkI, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · have hkI : k ∉ Finset.Ico h (N + h) := by rw [Finset.mem_Ico]; omega
      simp [hk1, hk2, hkI]
    · have hkI : k ∉ Finset.Ico h (N + h) := by rw [Finset.mem_Ico]; omega
      simp [hk1, hk2, hkI]
    · have hkI : k ∉ Finset.Ico h (N + h) := by rw [Finset.mem_Ico]; omega
      simp [hk1, hk2, hkI]
  have hfilter : (Finset.range (N + H)).filter (fun k => k ∈ Finset.Ico h (N + h)) =
      Finset.Ico h (N + h) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  have hsum_c : ∑ k ∈ Finset.range (N + H), tfvShiftWin f N k h * star (tfvShiftWin f N k h) =
      ∑ n ∈ Finset.range N, ((‖f n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_congr rfl fun k _ => hpt k, ← Finset.sum_filter, hfilter]
    refine Finset.sum_bij (fun k _ => k - h) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr (by omega)
    · intro k1 hk1 k2 hk2 heq; rw [Finset.mem_Ico] at hk1 hk2; omega
    · intro n hn; rw [Finset.mem_range] at hn; exact ⟨n + h, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k _; rfl
  rw [hsum_c, Complex.re_sum]
  simp only [Complex.ofReal_re]

private lemma tfv_shift_offdiag_sum (f : ℕ → ℂ) {N H h1 h2 : ℕ} (_hh1 : h1 < H)
    (hh2 : h2 < H) (hlt : h1 < h2) :
    ∑ k ∈ Finset.range (N + H), tfvShiftWin f N k h1 * star (tfvShiftWin f N k h2) =
      ∑ n ∈ Finset.range (N - (h2 - h1)), f (n + (h2 - h1)) * star (f n) := by
  let d := h2 - h1
  have hpt : ∀ k : ℕ, tfvShiftWin f N k h1 * star (tfvShiftWin f N k h2) =
      if k ∈ Finset.Ico h2 (N + h1) then f (k - h1) * star (f (k - h2)) else 0 := by
    intro k
    unfold tfvShiftWin
    by_cases ha : h1 ≤ k <;> by_cases hb : k - h1 < N <;>
      by_cases hc : h2 ≤ k <;> by_cases hd : k - h2 < N <;>
      simp [Finset.mem_Ico, ha, hb, hc, hd] <;> omega
  have hfilter : (Finset.range (N + H)).filter (fun k => k ∈ Finset.Ico h2 (N + h1)) =
      Finset.Ico h2 (N + h1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [Finset.sum_congr rfl fun k _ => hpt k, ← Finset.sum_filter, hfilter]
  refine Finset.sum_bij (fun k _ => k - h2) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr (by omega)
  · intro k1 hk1 k2 hk2 heq; rw [Finset.mem_Ico] at hk1 hk2; omega
  · intro n hn; rw [Finset.mem_range] at hn; exact ⟨n + h2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_Ico] at hk
    have hk_eq : k - h1 = (k - h2) + d := by dsimp [d]; omega
    rw [hk_eq]

/-- **Clean-Room `0`-Premise Van der Corput / Weyl-Shift `L²` Differencing Inequality:**
For any complex sequence `f : ℕ → ℂ` and `1 ≤ N, 1 ≤ H`:
`H^2 * ‖∑_{n < N} f n‖^2 ≤ (N + H) * (H * ∑_{n < N} ‖f n‖^2 + 2 * ∑_{d ∈ [1, H-1]} (H - d) * ‖∑_{n < N-d} f(n+d) star(f n)‖)`. -/
theorem tfv_van_der_corput_l2_differencing (f : ℕ → ℂ) {N H : ℕ} (_hN : 1 ≤ N) (hH : 1 ≤ H) :
    ((H : ℝ) ^ 2) * ‖∑ n ∈ Finset.range N, f n‖ ^ 2 ≤
      ((N + H : ℕ) : ℝ) *
        ((H : ℝ) * ∑ n ∈ Finset.range N, ‖f n‖ ^ 2 +
          2 * ∑ d ∈ Finset.Icc 1 (H - 1),
            ((H - d : ℕ) : ℝ) * ‖∑ n ∈ Finset.range (N - d), f (n + d) * star (f n)‖) := by
  have hsum_id : (H : ℂ) * ∑ n ∈ Finset.range N, f n =
      ∑ k ∈ Finset.range (N + H), ∑ h ∈ Finset.range H, tfvShiftWin f N k h := by
    rw [Finset.sum_comm]
    calc (H : ℂ) * ∑ n ∈ Finset.range N, f n
        = ∑ _h ∈ Finset.range H, ∑ n ∈ Finset.range N, f n := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ∑ h ∈ Finset.range H, ∑ k ∈ Finset.range (N + H), tfvShiftWin f N k h := by
            refine Finset.sum_congr rfl fun h hh => (tfv_sum_shiftWin f (Finset.mem_range.mp hh)).symm
  have hcs : ((H : ℝ) ^ 2) * ‖∑ n ∈ Finset.range N, f n‖ ^ 2 ≤
      ((N + H : ℕ) : ℝ) * ∑ k ∈ Finset.range (N + H), ‖∑ h ∈ Finset.range H, tfvShiftWin f N k h‖ ^ 2 := by
    have hnorm : (H : ℝ) * ‖∑ n ∈ Finset.range N, f n‖ ≤
        ∑ k ∈ Finset.range (N + H), (1 : ℝ) * ‖∑ h ∈ Finset.range H, tfvShiftWin f N k h‖ := by
      have hlhs : (H : ℝ) * ‖∑ n ∈ Finset.range N, f n‖ =
          ‖(H : ℂ) * ∑ n ∈ Finset.range N, f n‖ := by
        rw [norm_mul, Complex.norm_natCast]
      rw [hlhs, hsum_id]
      simpa using (norm_sum_le (Finset.range (N + H)) (fun k => ∑ h ∈ Finset.range H, tfvShiftWin f N k h))
    have hsq := mul_self_le_mul_self (by positivity) hnorm
    have hcs_real := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (N + H)) (fun _ => (1 : ℝ))
      (fun k => ‖∑ h ∈ Finset.range H, tfvShiftWin f N k h‖)
    have h1sq : ∑ _k ∈ Finset.range (N + H), (1 : ℝ) ^ 2 = ((N + H : ℕ) : ℝ) := by
      simp [Finset.sum_const]
    have hlhs_sq : ((H : ℝ) * ‖∑ n ∈ Finset.range N, f n‖) *
        ((H : ℝ) * ‖∑ n ∈ Finset.range N, f n‖) = ((H : ℝ) ^ 2) * ‖∑ n ∈ Finset.range N, f n‖ ^ 2 := by
      ring
    rw [← sq] at hsq
    rw [h1sq] at hcs_real
    linarith [hsq, hcs_real, hlhs_sq]
  have hexp : ∑ k ∈ Finset.range (N + H), ‖∑ h ∈ Finset.range H, tfvShiftWin f N k h‖ ^ 2 =
      ∑ p ∈ Finset.range H ×ˢ Finset.range H,
        (∑ k ∈ Finset.range (N + H), tfvShiftWin f N k p.1 * star (tfvShiftWin f N k p.2)).re := by
    have h1 : ∀ k : ℕ, ‖∑ h ∈ Finset.range H, tfvShiftWin f N k h‖ ^ 2 =
        (∑ p ∈ Finset.range H ×ˢ Finset.range H, tfvShiftWin f N k p.1 * star (tfvShiftWin f N k p.2)).re := by
      intro k
      rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
        ← Complex.mul_conj, ← Complex.star_def]
      rw [star_sum, Finset.sum_mul]
      let F : ℕ → ℕ → ℂ := fun h1 h2 => tfvShiftWin f N k h1 * star (tfvShiftWin f N k h2)
      have hprod : ∑ h1 ∈ Finset.range H, tfvShiftWin f N k h1 * ∑ h2 ∈ Finset.range H, star (tfvShiftWin f N k h2) =
          ∑ p ∈ Finset.range H ×ˢ Finset.range H, F p.1 p.2 := by
        have hsp := Finset.sum_product' (s := Finset.range H) (t := Finset.range H) (f := F)
        rw [hsp]
        refine Finset.sum_congr rfl fun h1 _ => ?_
        dsimp [F]
        exact Finset.mul_sum _ _ _
      rw [← hprod]
    rw [Finset.sum_congr rfl fun k _ => h1 k]
    simp_rw [Complex.re_sum]
    rw [Finset.sum_comm]
  have hdiag_set :
      ∑ p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p => p.1 = p.2),
          (∑ k ∈ Finset.range (N + H), tfvShiftWin f N k p.1 * star (tfvShiftWin f N k p.2)).re =
        (H : ℝ) * ∑ n ∈ Finset.range N, ‖f n‖ ^ 2 := by
    have hmap : ∑ p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p => p.1 = p.2),
          (∑ k ∈ Finset.range (N + H), tfvShiftWin f N k p.1 * star (tfvShiftWin f N k p.2)).re =
        ∑ _h ∈ Finset.range H, ∑ n ∈ Finset.range N, ‖f n‖ ^ 2 := by
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · intro p1 hp1 p2 hp2 heq
        have h1 := (Finset.mem_filter.mp hp1).2
        have h2 := (Finset.mem_filter.mp hp2).2
        ext <;> omega
      · intro h hh
        exact ⟨(h, h), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hh, hh⟩, rfl⟩, rfl⟩
      · intro p hp
        have hh1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        have heq := (Finset.mem_filter.mp hp).2
        rw [heq]
        exact tfv_shift_diag_sum f (by omega)
    rw [hmap, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  let corr (d : ℕ) : ℝ := ‖∑ n ∈ Finset.range (N - d), f (n + d) * star (f n)‖
  have hlt_set :
      ∑ p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p => p.1 < p.2),
          (∑ k ∈ Finset.range (N + H), tfvShiftWin f N k p.1 * star (tfvShiftWin f N k p.2)).re ≤
        ∑ d ∈ Finset.Icc 1 (H - 1), ((H - d : ℕ) : ℝ) * corr d := by
    have hfib :
        ∑ p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p => p.1 < p.2),
            (∑ k ∈ Finset.range (N + H), tfvShiftWin f N k p.1 * star (tfvShiftWin f N k p.2)).re =
          ∑ d ∈ Finset.Icc 1 (H - 1),
            ∑ p ∈ ((Finset.range H ×ˢ Finset.range H).filter (fun p => p.1 < p.2)).filter (fun p => p.2 - p.1 = d),
              (∑ k ∈ Finset.range (N + H), tfvShiftWin f N k p.1 * star (tfvShiftWin f N k p.2)).re := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
      have hp_prod := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hp_lt := (Finset.mem_filter.mp hp).2
      have hp2 := Finset.mem_range.mp hp_prod.2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [hfib]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_bnd := Finset.mem_Icc.mp hd
    let S_d := ((Finset.range H ×ˢ Finset.range H).filter (fun p => p.1 < p.2)).filter (fun p => p.2 - p.1 = d)
    have hcard_d : S_d.card ≤ H - d := by
      calc S_d.card
          = (S_d.image Prod.fst).card := by
              symm
              refine Finset.card_image_of_injOn fun p1 hp1 p2 hp2 heq => ?_
              have h1 := (Finset.mem_filter.mp hp1).2
              have h2 := (Finset.mem_filter.mp hp2).2
              have hlt1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
              have hlt2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2
              ext <;> omega
        _ ≤ (Finset.range (H - d)).card := by
              refine Finset.card_le_card fun h hh => ?_
              rcases Finset.mem_image.mp hh with ⟨p, hp, rfl⟩
              have hp2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
              have hd_eq := (Finset.mem_filter.mp hp).2
              have hlt_p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
              exact Finset.mem_range.mpr (by omega)
        _ = H - d := Finset.card_range _
    calc ∑ p ∈ S_d,
          (∑ k ∈ Finset.range (N + H), tfvShiftWin f N k p.1 * star (tfvShiftWin f N k p.2)).re
        ≤ ∑ _p ∈ S_d, corr d := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
            have hp2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
            have hlt_p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            have hd_eq := (Finset.mem_filter.mp hp).2
            rw [tfv_shift_offdiag_sum f hp1 hp2 hlt_p, hd_eq]
            exact Complex.re_le_norm _
      _ = (S_d.card : ℝ) * corr d := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((H - d : ℕ) : ℝ) * corr d :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_d) (norm_nonneg _)
  have hgt_set :
      ∑ p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p => p.2 < p.1),
          (∑ k ∈ Finset.range (N + H), tfvShiftWin f N k p.1 * star (tfvShiftWin f N k p.2)).re =
        ∑ p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p => p.1 < p.2),
          (∑ k ∈ Finset.range (N + H), tfvShiftWin f N k p.1 * star (tfvShiftWin f N k p.2)).re := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      have hp1 := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hlt := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1.2, hp1.1⟩, hlt⟩
    · intro p1 _ p2 _ heq; ext <;> [exact congrArg Prod.snd heq; exact congrArg Prod.fst heq]
    · intro q hq
      have hq1 := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
      have hlt := (Finset.mem_filter.mp hq).2
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq1.2, hq1.1⟩, hlt⟩, rfl⟩
    · intro p _
      have hconj :
          star (∑ k ∈ Finset.range (N + H), tfvShiftWin f N k p.2 * star (tfvShiftWin f N k p.1)) =
            ∑ k ∈ Finset.range (N + H), tfvShiftWin f N k p.1 * star (tfvShiftWin f N k p.2) := by
        rw [star_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [star_mul, star_star]
      rw [← hconj, Complex.star_def, Complex.conj_re]
  have hpart_total :
      ∑ p ∈ Finset.range H ×ˢ Finset.range H,
          (∑ k ∈ Finset.range (N + H), tfvShiftWin f N k p.1 * star (tfvShiftWin f N k p.2)).re =
        (∑ p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p => p.1 = p.2),
          (∑ k ∈ Finset.range (N + H), tfvShiftWin f N k p.1 * star (tfvShiftWin f N k p.2)).re) +
        (∑ p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p => p.1 < p.2),
          (∑ k ∈ Finset.range (N + H), tfvShiftWin f N k p.1 * star (tfvShiftWin f N k p.2)).re) +
        (∑ p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p => p.2 < p.1),
          (∑ k ∈ Finset.range (N + H), tfvShiftWin f N k p.1 * star (tfvShiftWin f N k p.2)).re) := by
    have h_ne :
        ∑ p ∈ Finset.range H ×ˢ Finset.range H,
            (∑ k ∈ Finset.range (N + H), tfvShiftWin f N k p.1 * star (tfvShiftWin f N k p.2)).re =
          (∑ p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p => p.1 = p.2),
            (∑ k ∈ Finset.range (N + H), tfvShiftWin f N k p.1 * star (tfvShiftWin f N k p.2)).re) +
          (∑ p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p => p.1 ≠ p.2),
            (∑ k ∈ Finset.range (N + H), tfvShiftWin f N k p.1 * star (tfvShiftWin f N k p.2)).re) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.range H ×ˢ Finset.range H)
        (fun p => p.1 = p.2) _).symm
    have h_split_ne :
        ∑ p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p => p.1 ≠ p.2),
            (∑ k ∈ Finset.range (N + H), tfvShiftWin f N k p.1 * star (tfvShiftWin f N k p.2)).re =
          (∑ p ∈ ((Finset.range H ×ˢ Finset.range H).filter (fun p => p.1 ≠ p.2)).filter
              (fun p => p.1 < p.2),
            (∑ k ∈ Finset.range (N + H), tfvShiftWin f N k p.1 * star (tfvShiftWin f N k p.2)).re) +
          (∑ p ∈ ((Finset.range H ×ˢ Finset.range H).filter (fun p => p.1 ≠ p.2)).filter
              (fun p => ¬ p.1 < p.2),
            (∑ k ∈ Finset.range (N + H), tfvShiftWin f N k p.1 * star (tfvShiftWin f N k p.2)).re) :=
      (Finset.sum_filter_add_sum_filter_not
        ((Finset.range H ×ˢ Finset.range H).filter (fun p : ℕ × ℕ => p.1 ≠ p.2))
        (fun p : ℕ × ℕ => p.1 < p.2) _).symm
    have hflt1 :
        ((Finset.range H ×ˢ Finset.range H).filter (fun p => p.1 ≠ p.2)).filter (fun p => p.1 < p.2) =
          (Finset.range H ×ˢ Finset.range H).filter (fun p => p.1 < p.2) := by
      ext p
      constructor
      · rintro h
        have h' := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h'.1).1, h'.2⟩
      · intro h
        have h' := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h'.1, by omega⟩, h'.2⟩
    have hflt2 :
        ((Finset.range H ×ˢ Finset.range H).filter (fun p => p.1 ≠ p.2)).filter (fun p => ¬ p.1 < p.2) =
          (Finset.range H ×ˢ Finset.range H).filter (fun p => p.2 < p.1) := by
      ext p
      constructor
      · intro h
        have h' := Finset.mem_filter.mp h
        have hne := (Finset.mem_filter.mp h'.1).2
        have hnot := h'.2
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h'.1).1, by omega⟩
      · intro h
        have h' := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h'.1, by omega⟩, by omega⟩
    rw [h_ne, h_split_ne, hflt1, hflt2, add_assoc]
  have hinner :
      ∑ k ∈ Finset.range (N + H), ‖∑ h ∈ Finset.range H, tfvShiftWin f N k h‖ ^ 2 ≤
        (H : ℝ) * ∑ n ∈ Finset.range N, ‖f n‖ ^ 2 +
          2 * ∑ d ∈ Finset.Icc 1 (H - 1), ((H - d : ℕ) : ℝ) * corr d := by
    rw [hexp, hpart_total, hdiag_set, hgt_set]
    linarith [hlt_set]
  have hNH_nn : (0 : ℝ) ≤ ((N + H : ℕ) : ℝ) := Nat.cast_nonneg _
  exact hcs.trans (mul_le_mul_of_nonneg_left hinner hNH_nn)

/-- **Unified Track 66F Principal Theorem (`#468`):**
Combines (1) exact Fejér-Fourier Birkhoff mode decomposition,
(2) unconditional `0`-premise `O(N^{-1/11})` `{2, 3}` Fejér-Weyl discrepancy bound,
(3) conditional `O(N^{-1/3 + ε})` sharpening under OpenAI Family 382 `TwoThreeLogIrrationalityExponentTwo`, and
(4) clean-room `0`-premise Van der Corput / Weyl-shift `L²` differencing inequality. -/
theorem two_three_fejer_equidistribution_and_van_der_corput_shift_bound :
    (∀ (θ x : ℝ) (H : ℕ) (a : ℤ → ℂ) {N : ℕ}, 1 ≤ N →
      fejerBirkhoffAvg θ x H a N - a 0 =
        ∑ m ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0, a m * oaiBirkhoffMode θ x m N) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N →
      let H := Nat.floor ((N : ℝ) ^ (1 / 11 : ℝ))
      1 ≤ H ∧ ∀ (x : ℝ) (a : ℤ → ℂ), (∀ m : ℤ, m ≠ 0 → ‖a m‖ ≤ 1) →
        (1 : ℝ) / ((H : ℝ) + 1) +
          ‖fejerBirkhoffAvg (Real.log 2 / Real.log 3) x H a N - a 0‖ ≤
            C * (N : ℝ) ^ (-(1 / 11 : ℝ))) ∧
    (TwoThreeLogIrrationalityExponentTwo → ∀ {ε : ℝ}, 0 < ε →
      ∃ C_ε : ℝ, 0 < C_ε ∧ ∀ (N : ℕ), 1 ≤ N →
        let H := Nat.floor ((N : ℝ) ^ (1 / (3 + ε)))
        1 ≤ H ∧ ∀ (x : ℝ) (a : ℤ → ℂ), (∀ m : ℤ, m ≠ 0 → ‖a m‖ ≤ 1) →
          (1 : ℝ) / ((H : ℝ) + 1) +
            ‖fejerBirkhoffAvg (Real.log 2 / Real.log 3) x H a N - a 0‖ ≤
              C_ε * (N : ℝ) ^ (-(1 / 3 : ℝ) + ε)) ∧
    (∀ (f : ℕ → ℂ) {N H : ℕ}, 1 ≤ N → 1 ≤ H →
      ((H : ℝ) ^ 2) * ‖∑ n ∈ Finset.range N, f n‖ ^ 2 ≤
        ((N + H : ℕ) : ℝ) *
          ((H : ℝ) * ∑ n ∈ Finset.range N, ‖f n‖ ^ 2 +
            2 * ∑ d ∈ Finset.Icc 1 (H - 1),
              ((H - d : ℕ) : ℝ) * ‖∑ n ∈ Finset.range (N - d), f (n + d) * star (f n)‖)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ x H a N hN
    exact tfv_fejerBirkhoffAvg_sub_zero_mode θ x H a hN
  · exact tfv_unconditional_fejer_weyl_one_eleventh
  · intro hmu ε hε
    exact tfv_conditional_fejer_weyl_one_third_plus_eps hmu hε
  · intro f N H hN hH
    exact tfv_van_der_corput_l2_differencing f hN hH

end CollatzAnalytic.TwoThreeFejerEquidistributionAndVanDerCorputCore
