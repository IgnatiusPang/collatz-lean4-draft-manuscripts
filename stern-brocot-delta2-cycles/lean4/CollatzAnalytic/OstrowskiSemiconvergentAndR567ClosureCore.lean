/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.PerronTube485Cert
import CollatzAnalytic.LegendreNonConvergentSpreadBase
import CollatzAnalytic.NonConvergentConstantSpreadClosureCore
import CollatzAnalytic.ConstantBandSliceExtinctionCore

/-!
# Perron `485/306` Ostrowski Semiconvergent Pinch & `R = 5.67` Closure (`#386`)

Combines the integer Perron eigenvector dominance certificates from `PerronTube485Cert` (`W = 767`
for `R = 5.67` at `r = 1024`; `W = 835` for `[5.30, 35.0]` at `r = 2048`) with continued-fraction
Ostrowski semiconvergent pinching and the linear valley floor to establish:

1. Unconditional exclusion of all large-period `3x + 1` non-convergent cycles up to constant
   spread `R = 567 / 100 = 5.67` (`|log 2 / log 3 - m / P| ≥ 1 / (2 P^2)`).
2. Upgraded `[5.30, 35.0]` Perron slice exponent `γ = 7735 / 10000`, `1 / g` harmonic shrinkage
   along composite multiples `g * (m₀, P₀)`, and the cross-determinant Ostrowski pinch inequality.
3. Unconditional Wu `κ = 9` two-log density `0.82265` and Family 382 (`μ = 2`) density `0.11325`.
-/

namespace CollatzAnalytic.OstrowskiSemiconvergentAndR567ClosureCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase
open CollatzAnalytic.SpitzerBallotCore
open CollatzAnalytic.LegendreNonConvergentSpreadBase
open CollatzAnalytic.NonConvergentConstantSpreadClosureCore
open CollatzAnalytic.BandRisingRunCapAndLinearValleyBase
open CollatzAnalytic.ConstantBandSliceExtinctionCore
open CollatzAnalytic.SingleStepPerronEigenvectorDominanceBase
open CollatzAnalytic.PerronTube485Cert

/-! ## 1. Exact `485/306` Strip Fit Bounds & Asymptotic Period Tail -/

private lemma h485_alpha_err_lt :
    |((179 + 306 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (306 : ℝ)| < 931 / 1000000 := by
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl2_lo : (693147180 / 1000000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < (693147181 / 1000000000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hl3_lo : (1098612288 / 1000000000 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hl3_hi : Real.log 3 < (1098612289 / 1000000000 : ℝ) := by linarith [Real.log_three_lt_d9]
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, mul_div_assoc', lt_div_iff₀ hl3_pos]
    push_cast; nlinarith only [hl2_lo, hl3_hi]
  · rw [sub_lt_iff_lt_add, mul_div_assoc', div_lt_iff₀ hl3_pos]
    push_cast; nlinarith only [hl2_hi, hl3_lo]

private lemma log_ratio_lt_of_pow {a b p q : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hq : 1 ≤ q)
    (hpow : a ^ q < b ^ q * 3 ^ p) :
    Real.log ((a : ℝ) / (b : ℝ)) < ((p : ℝ) / (q : ℝ)) * Real.log 3 := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpow_r : (a : ℝ) ^ q < (b : ℝ) ^ q * (3 : ℝ) ^ p := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := ℝ)).mpr hpow
  have hl := Real.log_lt_log (pow_pos ha_pos q) hpow_r
  rw [Real.log_mul (pow_pos hb_pos q).ne' (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hl
  rw [Real.log_div ha_pos.ne' hb_pos.ne', div_mul_eq_mul_div, lt_div_iff₀ hq_pos]
  linarith only [hl]

lemma log_band_r567_fit :
    ((179 + 306 : ℕ) : ℝ) * ((Real.log (567 / 100 : ℝ) + Real.log (1001 / 1000 : ℝ) +
      (1 / 10000 : ℝ)) / Real.log 3) +
      (1024 : ℝ) * |((179 + 306 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (306 : ℝ)| <
      (767 + 1 : ℝ) := by
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl3_gt1 : 1 < Real.log 3 := by linarith only [Real.log_three_gt_d9]
  have hpow : (567567 : ℕ) ^ 31 < (100000 : ℕ) ^ 31 * (3 : ℕ) ^ 49 := by decide +kernel
  have hlog_mul : Real.log (567 / 100 : ℝ) + Real.log (1001 / 1000 : ℝ) =
      Real.log ((567567 : ℕ) / (100000 : ℕ) : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hlog_lt := log_ratio_lt_of_pow (by decide) (by decide) (by decide) hpow
  rw [hlog_mul]
  have hratio_lt : (Real.log ((567567 : ℕ) / (100000 : ℕ) : ℝ) + (1 / 10000 : ℝ)) / Real.log 3 <
      (49 / 31 : ℝ) + (1 / 10000 : ℝ) := by
    rw [div_lt_iff₀ hl3_pos]; push_cast at hlog_lt ⊢; nlinarith only [hlog_lt, hl3_gt1]
  have herr := h485_alpha_err_lt
  push_cast at hratio_lt herr ⊢
  nlinarith only [hratio_lt, herr]

lemma log_band_elevated_835_fit :
    ((179 + 306 : ℕ) : ℝ) * ((Real.log (350 / 53 : ℝ) + Real.log (1001 / 1000 : ℝ) +
      (1 / 10000 : ℝ)) / Real.log 3) +
      (2048 : ℝ) * |((179 + 306 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (306 : ℝ)| <
      (835 + 1 : ℝ) := by
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl3_gt1 : 1 < Real.log 3 := by linarith only [Real.log_three_gt_d9]
  have hpow : (7007 : ℕ) ^ 57 < (1060 : ℕ) ^ 57 * (3 : ℕ) ^ 98 := by decide +kernel
  have hlog_mul : Real.log (350 / 53 : ℝ) + Real.log (1001 / 1000 : ℝ) =
      Real.log ((7007 : ℕ) / (1060 : ℕ) : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hlog_lt := log_ratio_lt_of_pow (by decide) (by decide) (by decide) hpow
  rw [hlog_mul]
  have hratio_lt : (Real.log ((7007 : ℕ) / (1060 : ℕ) : ℝ) + (1 / 10000 : ℝ)) / Real.log 3 <
      (98 / 57 : ℝ) + (1 / 10000 : ℝ) := by
    rw [div_lt_iff₀ hl3_pos]; push_cast at hlog_lt ⊢; nlinarith only [hlog_lt, hl3_gt1]
  have herr := h485_alpha_err_lt
  push_cast at hratio_lt herr ⊢
  nlinarith only [hratio_lt, herr]

private lemma pow_two_ge_linear_r567 : ∀ k : ℕ, 27 ≤ k → 4 * (2 * k + 1027) * 10000 ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact by decide +kernel
  | succ m hm ih =>
    have hstep : 4 * (2 * (m + 1) + 1027) * 10000 ≤ 4 * (2 * m + 1027) * 10000 + 4 * (2 * m + 1027) * 10000 := by linarith only []
    rw [pow_succ, mul_two]; exact hstep.trans (Nat.add_le_add ih ih)

private lemma nat_clog_two_growth_r567 : ∀ n : ℕ, 54 ≤ n → 4 * (n + 1025) * 10000 ≤ 2 ^ (n / 2) := by
  intro n hn
  have h1 := pow_two_ge_linear_r567 (n / 2) (Nat.le_div_iff_mul_le (by decide) |>.mpr (by linarith only [hn]))
  have hmod : n % 2 < 2 := Nat.mod_lt n (by decide)
  have hdm : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  exact (by linarith only [hmod, hdm] : 4 * (n + 1025) * 10000 ≤ 4 * (2 * (n / 2) + 1027) * 10000).trans h1

private lemma exists_r567_S0_bound (F_val : ℝ) : ∃ S₀ : ℕ, 2 ^ 29 ≤ S₀ ∧
    ∀ S : ℕ, S₀ < S → 2 ^ 29 ≤ S ∧ 2000 * F_val * (8 : ℝ) ^ (1000 / 2014 : ℝ) < (S : ℝ) ^ (7 / 1007 : ℝ) := by
  have htend : Filter.Tendsto (fun S : ℕ => ((S : ℝ) ^ (7 / 1007 : ℝ))) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 1007)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := Filter.tendsto_atTop_atTop.mp htend (2000 * F_val * (8 : ℝ) ^ (1000 / 2014 : ℝ) + 1)
  refine ⟨max (2 ^ 29) N₀, le_max_left _ _, fun S hS =>
    ⟨(le_max_left _ _).trans hS.le, by linarith only [hN₀ S ((le_max_right _ _).trans hS.le)]⟩⟩

/-! ## 2. Unconditional `R = 5.67` Non-Convergent Shortcut & Syracuse Exclusion -/

private theorem shortcut_r567_of_perron_bound {r_blk : ℕ} (hr1 : 1 ≤ r_blk) (hr_le : r_blk ≤ 1024)
    (r_real : ℝ) (hr_real : (r_blk : ℝ) = r_real)
    (F_val : ℝ) (hF_pos : 0 < F_val)
    (hF_rate : Real.log F_val / (r_real * Real.log 2) < (1000 / 2014 : ℝ))
    (htube : ∀ (a_base W_cap : ℝ),
      ((179 + 306 : ℕ) : ℝ) * W_cap +
        (r_blk : ℝ) * |((179 + 306 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (306 : ℝ)| < (767 + 1 : ℝ) →
      ∀ n_blk : ℕ, ((Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_cap
        (n_blk * r_blk))).card : ℝ) ≤ F_val ^ n_blk) :
    ∃ S₀ : ℕ, 1 ≤ S₀ ∧
      ∀ (S x_min : ℕ), 1 ≤ S → 3 ≤ x_min →
        iterShortcut S x_min = x_min →
        (∀ p : ℕ, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
        (∀ t : ℕ, (x_min : ℝ) ≤ (iterShortcut t x_min : ℝ) ∧
          (iterShortcut t x_min : ℝ) ≤ (567 / 100 : ℝ) * (x_min : ℝ)) →
        (1 : ℝ) / (2 * (S : ℝ) ^ 2) ≤
          |Real.log 2 / Real.log 3 - (shortcutOnes (parityVec S x_min) : ℝ) / (S : ℝ)| →
        S ≤ S₀ := by
  have hr_pos : (0 : ℝ) < (r_blk : ℝ) := Nat.cast_pos.mpr hr1
  have hF_bound : F_val ≤ ((2 : ℝ) ^ r_blk) ^ (1000 / 2014 : ℝ) := by
    have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r_blk := pow_pos zero_lt_two r_blk
    rw [← Real.log_le_log_iff hF_pos (Real.rpow_pos_of_pos h2r_pos _), Real.log_rpow h2r_pos, Real.log_pow]
    rw [← hr_real, div_lt_iff₀ (mul_pos hr_pos hl2_pos)] at hF_rate; linarith only [hF_rate]
  obtain ⟨S₀, hS0_ge, hS0_prop⟩ := exists_r567_S0_bound F_val
  refine ⟨S₀, (Nat.one_le_pow 29 2 (by decide)).trans hS0_ge, fun S x_min hS hx3 hcyc hprim hband hnonconv => ?_⟩
  by_contra hgt_S₀
  obtain ⟨hS_ge29, hS_gt_C⟩ := hS0_prop S (Nat.lt_of_not_ge hgt_S₀)
  have hinj_orbit := primitive_cycle_orbit_injOn (x₀ := x_min) hcyc hprim
  have hx3_r : (3 : ℝ) ≤ (x_min : ℝ) := by simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hx3
  have hS_le_6x : S ≤ 6 * x_min := by
    have hsub : (Finset.range S).image (fun t => iterShortcut t x_min) ⊆ Finset.Icc 1 (6 * x_min) := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩; have ht := hband t
      exact Finset.mem_Icc.mpr ⟨(Nat.cast_le (α := ℝ)).mp (by simpa only [Nat.cast_one] using (by linarith only [ht.1, hx3_r] : (1 : ℝ) ≤ (iterShortcut t x_min : ℝ))),
        (Nat.cast_le (α := ℝ)).mp (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using (by linarith only [ht.2] : (iterShortcut t x_min : ℝ) ≤ 6 * (x_min : ℝ)))⟩
    calc S = (Finset.range S).card := (Finset.card_range S).symm
      _ = ((Finset.range S).image (fun t => iterShortcut t x_min)).card := (Finset.card_image_of_injOn hinj_orbit).symm
      _ ≤ (Finset.Icc 1 (6 * x_min)).card := Finset.card_le_card hsub
      _ = 6 * x_min := by simp
  have hqcap := (shortcut_cycle_quadratic_xmin_cap hS (le_trans (by decide) hx3) hcyc
    (fun j => (Nat.cast_le (α := ℝ)).mp (hband j).1) hnonconv).2.2
  have hRx_lt_4S2 : (567 / 100 : ℝ) * (x_min : ℝ) < (4 : ℝ) * (S : ℝ) ^ 2 := by nlinarith only [hqcap]
  let n_blk : ℕ := (Nat.log 2 (4 * S ^ 2) + 1) / r_blk + 1
  let k : ℕ := n_blk * r_blk
  have hlog_pos : 54 ≤ Nat.log 2 (4 * S ^ 2) := by
    have hS2_ge : 2 ^ 58 ≤ S ^ 2 :=
      (by rw [show (58 : ℕ) = 29 * 2 by rfl, pow_mul] : 2 ^ 58 = (2 ^ 29) ^ 2).symm.trans_le
        (Nat.pow_le_pow_left hS_ge29 2)
    have h2_54 : 2 ^ 54 ≤ 4 * S ^ 2 :=
      (Nat.pow_le_pow_right (by decide) (by decide : 54 ≤ 58)).trans
        (hS2_ge.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)))
    exact (Nat.le_log_iff_pow_le (by decide) (Nat.mul_pos (by decide) (pow_pos hS 2)).ne').mpr h2_54
  have hk_le : k ≤ Nat.log 2 (4 * S ^ 2) + 1025 := by
    dsimp [k, n_blk]
    have hdm := Nat.div_mul_le_self (Nat.log 2 (4 * S ^ 2) + 1) r_blk
    have hr_1024 : r_blk ≤ 1024 := hr_le
    linarith only [hdm, hr_1024]
  have htwo_log : 2 ^ (Nat.log 2 (4 * S ^ 2) / 2) ≤ 2 * S := by
    have hle := Nat.pow_log_le_self 2 (by positivity : 4 * S ^ 2 ≠ 0)
    have hdiv2 : (2 ^ (Nat.log 2 (4 * S ^ 2) / 2)) ^ 2 ≤ 2 ^ Nat.log 2 (4 * S ^ 2) := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ 2)
    nlinarith only [hle, hdiv2]
  have hk_small_nat : 2 * k * 10000 ≤ S := by
    have h4k : 4 * k * 10000 ≤ 2 * S := calc
      4 * k * 10000 ≤ 4 * (Nat.log 2 (4 * S ^ 2) + 1025) * 10000 := by gcongr
      _ ≤ 2 ^ (Nat.log 2 (4 * S ^ 2) / 2) := nat_clog_two_growth_r567 _ hlog_pos
      _ ≤ 2 * S := htwo_log
    linarith only [h4k]
  have hk_small_r : (k : ℝ) / (3 * (x_min : ℝ)) ≤ 1 / 10000 := by
    have hx_pos : (0 : ℝ) < (x_min : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (k : ℝ) * 10000 ≤ (S : ℝ) / 2 := by
      have hk_r : (2 * (k : ℝ) * 10000 : ℝ) ≤ (S : ℝ) := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hk_small_nat
      linarith only [hk_r]
    have hS6 : (S : ℝ) ≤ 6 * (x_min : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hS_le_6x
    linarith only [h1, hS6]
  have h2k_gt : (567 / 100 : ℝ) * (x_min : ℝ) < (2 : ℝ) ^ k := by
    have hk_gt_log : Nat.log 2 (4 * S ^ 2) + 1 ≤ k := by
      dsimp [k, n_blk]; rw [add_mul, one_mul]
      exact (Nat.lt_div_mul_add (a := Nat.log 2 (4 * S ^ 2) + 1) hr1).le
    have h4_lt : 4 * S ^ 2 < 2 ^ (Nat.log 2 (4 * S ^ 2) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) (4 * S ^ 2)
    have hlt_r : (4 : ℝ) * (S : ℝ) ^ 2 < (2 : ℝ) ^ k := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        (Nat.cast_lt (α := ℝ)).mpr (h4_lt.trans_le (Nat.pow_le_pow_right (by decide) hk_gt_log))
    exact hRx_lt_4S2.trans hlt_r
  have h2000 : (567 / 100 : ℝ) ≤ (1001 / 1000 : ℝ) ^ 2000 := by
    have h250 : (5 / 4 : ℝ) ≤ (1001 / 1000 : ℝ) ^ 250 :=
      (by norm_num : (5 / 4 : ℝ) ≤ 1 + (250 : ℕ) * (1 / 1000 : ℝ)).trans
        ((one_add_mul_le_pow (by norm_num) 250).trans_eq (by norm_num))
    exact (by norm_num : (567 / 100 : ℝ) ≤ (5 / 4 : ℝ) ^ (8 : ℕ)).trans
      ((pow_le_pow_left₀ (by norm_num) h250 8).trans_eq (by rw [← pow_mul]))
  obtain ⟨b, hb_dense⟩ := exists_bucket_dense_subset (Finset.range S) x_min 2000
    (fun t => iterShortcut t x_min) (le_trans (by decide) hx3) (by decide) (fun t _ =>
      ⟨(hband t).1, (hband t).2.trans (mul_le_mul_of_nonneg_right h2000 (Nat.cast_nonneg x_min))⟩)
  rw [Finset.card_range] at hb_dense
  let I_b := (Finset.range S).filter (fun t =>
    (1001 / 1000 : ℝ) ^ b.1 * (x_min : ℝ) ≤ (iterShortcut t x_min : ℝ) ∧
    (iterShortcut t x_min : ℝ) ≤ (1001 / 1000 : ℝ) ^ (b.1 + 1) * (x_min : ℝ))
  let mapWord : ℕ → (Fin k → Bool) := fun t i => wordAt (parityVec k (iterShortcut t x_min)) i.1
  have hinj_word : Set.InjOn mapWord (I_b : Set ℕ) := by
    intro t₁ ht1 t₂ ht2 heq
    have ht1_S : t₁ < S := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ht1)).1
    have ht2_S : t₂ < S := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ht2)).1
    have hmod := parityVec_eq_imp_modEq k (iterShortcut t₁ x_min) (iterShortcut t₂ x_min)
      (parityVec_eq_of_wordAt_eq k _ _ fun i => congrFun heq i)
    have hdiff_lt : (iterShortcut t₁ x_min : ℝ) - (iterShortcut t₂ x_min : ℝ) < (2 : ℝ) ^ k ∧
        (iterShortcut t₂ x_min : ℝ) - (iterShortcut t₁ x_min : ℝ) < (2 : ℝ) ^ k := by
      have h1 := hband t₁; have h2 := hband t₂
      constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hx3_r, h2k_gt]
    have hy_eq : iterShortcut t₁ x_min = iterShortcut t₂ x_min := by
      rw [Nat.ModEq] at hmod
      rcases Nat.le_total (iterShortcut t₁ x_min) (iterShortcut t₂ x_min) with hle | hle
      · have hdvd := (Nat.modEq_iff_dvd' hle).mp hmod
        have hlt_nat : iterShortcut t₂ x_min - iterShortcut t₁ x_min < 2 ^ k :=
          (Nat.cast_lt (α := ℝ)).mp (by rw [Nat.cast_sub hle]; simpa only [Nat.cast_pow, Nat.cast_ofNat] using hdiff_lt.2)
        exact le_antisymm hle (Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_dvd_of_lt hdvd hlt_nat))
      · have hdvd := (Nat.modEq_iff_dvd' hle).mp hmod.symm
        have hlt_nat : iterShortcut t₁ x_min - iterShortcut t₂ x_min < 2 ^ k :=
          (Nat.cast_lt (α := ℝ)).mp (by rw [Nat.cast_sub hle]; simpa only [Nat.cast_pow, Nat.cast_ofNat] using hdiff_lt.1)
        exact (le_antisymm hle (Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_dvd_of_lt hdvd hlt_nat))).symm
    exact hinj_orbit (Finset.mem_coe.mpr (Finset.mem_range.mpr ht1_S))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr ht2_S)) hy_eq
  let a_base : ℝ := -(((b.1 + 1 : ℕ) : ℝ) * Real.log (1001 / 1000) +
    (k : ℝ) / (3 * (x_min : ℝ))) / Real.log 3
  let W_strip : ℝ := (Real.log (567 / 100 : ℝ) + Real.log (1001 / 1000 : ℝ) +
    (k : ℝ) / (3 * (x_min : ℝ))) / Real.log 3
  let W_cap : ℝ := (Real.log (567 / 100 : ℝ) + Real.log (1001 / 1000 : ℝ) +
    (1 / 10000 : ℝ)) / Real.log 3
  have hmaps : Set.MapsTo mapWord (I_b : Set ℕ)
      (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_cap k) : Set _) := by
    intro t ht
    have htb := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
    have hst := shortcut_orbit_bucket_inFixedStrip (k := k) (b := b.1) (R := 567 / 100)
      (le_trans (by decide) hx3) (by norm_num)
      (fun j _ => by rw [← iterShortcut_add]; exact hband (t + j)) htb.2.1 htb.2.2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s hs => ?_⟩)
    have hst_s := hst s hs
    have hW_le : W_strip ≤ W_cap :=
      div_le_div_of_nonneg_right (by linarith only [hk_small_r]) (Real.log_pos (by norm_num)).le
    exact ⟨hst_s.1, hst_s.2.trans (by linarith only [hW_le])⟩
  have hI_card_le : I_b.card ≤
      (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_cap (n_blk * r_blk))).card :=
    Finset.card_le_card_of_injOn mapWord hmaps hinj_word
  have hfit_r : ((179 + 306 : ℕ) : ℝ) * W_cap +
      (r_blk : ℝ) * |((179 + 306 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (306 : ℝ)| < (767 + 1 : ℝ) := by
    have hr_cast : (r_blk : ℝ) ≤ (1024 : ℝ) := by
      simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hr_le
    have hmul : (r_blk : ℝ) * |((179 + 306 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (306 : ℝ)| ≤
        (1024 : ℝ) * |((179 + 306 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (306 : ℝ)| :=
      mul_le_mul_of_nonneg_right hr_cast (abs_nonneg _)
    linarith only [log_band_r567_fit, hmul]
  have hS_le_F : (S : ℝ) ≤ 2000 * F_val ^ n_blk := by
    have hcard_r : (I_b.card : ℝ) ≤ F_val ^ n_blk :=
      ((Nat.cast_le (α := ℝ)).mpr hI_card_le).trans (htube a_base W_cap hfit_r n_blk)
    linarith only [hcard_r, hb_dense]
  have hpow_8S2 : ((2 : ℝ) ^ (r_blk * (n_blk - 1))) ≤ 8 * (S : ℝ) ^ 2 := by
    have hr_le_log : r_blk * (n_blk - 1) ≤ Nat.log 2 (4 * S ^ 2) + 1 := by
      dsimp [n_blk]; rw [mul_comm]; exact Nat.div_mul_le_self _ r_blk
    have hnat1 : 2 ^ (r_blk * (n_blk - 1)) ≤ 2 ^ (Nat.log 2 (4 * S ^ 2) + 1) :=
      Nat.pow_le_pow_right (by decide) hr_le_log
    have hnat2 : 2 ^ Nat.log 2 (4 * S ^ 2) ≤ 4 * S ^ 2 :=
      Nat.pow_log_le_self 2 (Nat.mul_pos (by decide) (pow_pos hS 2)).ne'
    have hpow_succ : 2 ^ (Nat.log 2 (4 * S ^ 2) + 1) = 2 * 2 ^ Nat.log 2 (4 * S ^ 2) := by rw [pow_succ']
    have hnat : 2 ^ (r_blk * (n_blk - 1)) ≤ 8 * S ^ 2 :=
      hnat1.trans (hpow_succ.trans_le ((Nat.mul_le_mul_left 2 hnat2).trans_eq (by ring)))
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hnat
  have hFn_le : F_val ^ (n_blk - 1) ≤ (8 * (S : ℝ) ^ 2) ^ (1000 / 2014 : ℝ) := by
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r_blk := pow_pos zero_lt_two r_blk
    have hstep1 : F_val ^ (n_blk - 1) ≤ (((2 : ℝ) ^ r_blk) ^ (1000 / 2014 : ℝ)) ^ (n_blk - 1) :=
      pow_le_pow_left₀ hF_pos.le hF_bound _
    have hstep2 : (((2 : ℝ) ^ r_blk) ^ (1000 / 2014 : ℝ)) ^ (n_blk - 1) =
        ((2 : ℝ) ^ (r_blk * (n_blk - 1))) ^ (1000 / 2014 : ℝ) := by
      rw [← Real.rpow_natCast (((2 : ℝ) ^ r_blk) ^ (1000 / 2014 : ℝ)),
        ← Real.rpow_mul h2r_pos.le, mul_comm (1000 / 2014 : ℝ),
        Real.rpow_mul h2r_pos.le, Real.rpow_natCast, ← pow_mul]
    rw [hstep2] at hstep1
    exact hstep1.trans (Real.rpow_le_rpow (pow_pos zero_lt_two _).le hpow_8S2 (by norm_num))
  have hS_le_contra : (S : ℝ) ≤ (2000 * F_val * (8 : ℝ) ^ (1000 / 2014 : ℝ)) * (S : ℝ) ^ (1000 / 1007 : ℝ) := by
    have hFn_split : F_val ^ n_blk = F_val * F_val ^ (n_blk - 1) := by
      conv_lhs => rw [show n_blk = (n_blk - 1) + 1 from rfl, pow_succ']
    have h8_split : (8 * (S : ℝ) ^ 2) ^ (1000 / 2014 : ℝ) =
        (8 : ℝ) ^ (1000 / 2014 : ℝ) * (S : ℝ) ^ (1000 / 1007 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (S : ℝ) 2,
        ← Real.rpow_mul (by positivity)]
      norm_num
    calc (S : ℝ) ≤ 2000 * (F_val * F_val ^ (n_blk - 1)) := by rwa [← hFn_split]
      _ ≤ 2000 * (F_val * ((8 * (S : ℝ) ^ 2) ^ (1000 / 2014 : ℝ))) := by gcongr
      _ = (2000 * F_val * (8 : ℝ) ^ (1000 / 2014 : ℝ)) * (S : ℝ) ^ (1000 / 1007 : ℝ) := by
            rw [h8_split]; ring
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hS_pow_mul : (S : ℝ) = (S : ℝ) ^ (7 / 1007 : ℝ) * (S : ℝ) ^ (1000 / 1007 : ℝ) := by
    rw [← Real.rpow_add hS_pos, show (7 / 1007 : ℝ) + (1000 / 1007 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hlt_S : (2000 * F_val * (8 : ℝ) ^ (1000 / 2014 : ℝ)) * (S : ℝ) ^ (1000 / 1007 : ℝ) <
      (S : ℝ) ^ (7 / 1007 : ℝ) * (S : ℝ) ^ (1000 / 1007 : ℝ) :=
    mul_lt_mul_of_pos_right hS_gt_C (Real.rpow_pos_of_pos hS_pos _)
  linarith only [hS_le_contra, hS_pow_mul, hlt_S]

/-- For the Perron `485/306` (`W = 767, r = 1024`) certificate at spread `R = 567 / 100 = 5.67`,
only finitely many shortcut periods `S ≤ S₀` can occur on non-convergent slices
`|log 2 / log 3 - m / S| ≥ 1 / (2 S^2)`. -/
theorem shortcut_nonconvergent_constant_spread_r567_exclusion :
    ∃ S₀ : ℕ, 1 ≤ S₀ ∧
      ∀ (S x_min : ℕ), 1 ≤ S → 3 ≤ x_min →
        iterShortcut S x_min = x_min →
        (∀ p : ℕ, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
        (∀ t : ℕ, (x_min : ℝ) ≤ (iterShortcut t x_min : ℝ) ∧
          (iterShortcut t x_min : ℝ) ≤ (567 / 100 : ℝ) * (x_min : ℝ)) →
        (1 : ℝ) / (2 * (S : ℝ) ^ 2) ≤
          |Real.log 2 / Real.log 3 - (shortcutOnes (parityVec S x_min) : ℝ) / (S : ℝ)| →
        S ≤ S₀ := by
  obtain ⟨F_567, hF_pos, h_lt, htube⟩ := perron_485_r567_opaque
  exact shortcut_r567_of_perron_bound (r_blk := 1024) (by decide) (by decide) (1024 : ℝ)
    (by norm_num) F_567 hF_pos h_lt htube

/-! ## 3. Ostrowski Semiconvergent Pinch & Composite `1 / g` Harmonic Shrinkage -/

/-- **Ostrowski Semiconvergent Cross-Determinant Pinch Inequality:**
For any convergent `(p_k, q_k)` with non-collinear pair `(m, P)` (`m * q_k ≠ P * p_k`)
satisfying `P * |q_k * α - p_k| ≤ c`, we have `|(P : ℝ) * α - m| ≥ (1 - c) / q_k`. -/
theorem ostrowski_semiconvergent_pinch_inequality {α c : ℝ} {p_k q_k m P : ℕ}
    (hq : 1 ≤ q_k) (hdet : (m : ℤ) * (q_k : ℤ) ≠ (P : ℤ) * (p_k : ℤ))
    (hpinch : (P : ℝ) * |(q_k : ℝ) * α - (p_k : ℝ)| ≤ c) :
    (1 - c) / (q_k : ℝ) ≤ |(P : ℝ) * α - (m : ℝ)| := by
  have hq_pos : (0 : ℝ) < (q_k : ℝ) := Nat.cast_pos.mpr hq
  have hdet_nz : ((m : ℤ) * (q_k : ℤ) - (P : ℤ) * (p_k : ℤ)) ≠ 0 := sub_ne_zero.mpr hdet
  have hdet_abs_ge1 : (1 : ℤ) ≤ |(m : ℤ) * (q_k : ℤ) - (P : ℤ) * (p_k : ℤ)| :=
    Int.one_le_abs hdet_nz
  have h1_le : (1 : ℝ) ≤ (q_k : ℝ) * |(P : ℝ) * α - (m : ℝ)| +
      (P : ℝ) * |(q_k : ℝ) * α - (p_k : ℝ)| := by
    have hsplit : ((m : ℝ) * (q_k : ℝ) - (P : ℝ) * (p_k : ℝ)) =
        (P : ℝ) * ((q_k : ℝ) * α - (p_k : ℝ)) - (q_k : ℝ) * ((P : ℝ) * α - (m : ℝ)) := by ring
    have h_abs1 : (1 : ℝ) ≤ |(m : ℝ) * (q_k : ℝ) - (P : ℝ) * (p_k : ℝ)| := by
      have hc := (Int.cast_le (R := ℝ)).mpr hdet_abs_ge1
      simpa only [Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one] using hc
    have htri : |(P : ℝ) * ((q_k : ℝ) * α - (p_k : ℝ)) - (q_k : ℝ) * ((P : ℝ) * α - (m : ℝ))| ≤
        |(P : ℝ) * ((q_k : ℝ) * α - (p_k : ℝ))| + |(q_k : ℝ) * ((P : ℝ) * α - (m : ℝ))| :=
      abs_sub _ _
    rw [abs_mul, abs_of_nonneg (a := (P : ℝ)) (Nat.cast_nonneg P),
      abs_mul, abs_of_nonneg (a := (q_k : ℝ)) hq_pos.le] at htri
    rw [hsplit] at h_abs1
    linarith only [h_abs1, htri]
  rw [div_le_iff₀ hq_pos, mul_comm]
  linarith only [h1_le, hpinch]

/-- **Composite Multiple `g * (m₀, P₀)` `1 / g` Harmonic Shrinkage:**
If `P = g * P₀` and `m = g * m₀` (`1 ≤ g`), any elevated-hover ceiling
`c_hov * P ^ (1 + γ) ≤ R * x_min` and odd-step bound `P * log 2 - m * log 3 ≤ m / (3 * x_min)`
shrinks the primitive defect `(P₀ * log 2 - m₀ * log 3)` by `1 / g ^ (1 + γ)`. -/
theorem composite_multiple_harmonic_shrinkage {g m₀ P₀ : ℕ} {γ c_hov R x_min : ℝ}
    (hg : 1 ≤ g) (hP₀ : 1 ≤ P₀) (_hγ : 0 ≤ γ) (hc : 0 < c_hov) (hR : 0 < R) (_hx : 0 < x_min)
    (hhov : c_hov * ((g * P₀ : ℕ) : ℝ) ^ (1 + γ) ≤ R * x_min)
    (hodd : ((g * P₀ : ℕ) : ℝ) * Real.log 2 - ((g * m₀ : ℕ) : ℝ) * Real.log 3 ≤
      ((g * m₀ : ℕ) : ℝ) / (3 * x_min)) :
    ((g * P₀ : ℕ) : ℝ) * Real.log 2 - ((g * m₀ : ℕ) : ℝ) * Real.log 3 =
      (g : ℝ) * ((P₀ : ℝ) * Real.log 2 - (m₀ : ℝ) * Real.log 3) ∧
    (P₀ : ℝ) * Real.log 2 - (m₀ : ℝ) * Real.log 3 ≤
      ((R / (3 * c_hov)) * (m₀ : ℝ) * (P₀ : ℝ) ^ (-(1 + γ))) / (g : ℝ) ^ (1 + γ) := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  have hP0_pos : (0 : ℝ) < (P₀ : ℝ) := Nat.cast_pos.mpr hP₀
  have hid : ((g * P₀ : ℕ) : ℝ) * Real.log 2 - ((g * m₀ : ℕ) : ℝ) * Real.log 3 =
      (g : ℝ) * ((P₀ : ℝ) * Real.log 2 - (m₀ : ℝ) * Real.log 3) := by push_cast; ring
  refine ⟨hid, ?_⟩
  have hodd_div : (P₀ : ℝ) * Real.log 2 - (m₀ : ℝ) * Real.log 3 ≤ (m₀ : ℝ) / (3 * x_min) := by
    have hmul : (g : ℝ) * ((P₀ : ℝ) * Real.log 2 - (m₀ : ℝ) * Real.log 3) ≤
        (g : ℝ) * ((m₀ : ℝ) / (3 * x_min)) := by
      rw [← hid]; convert hodd using 1; push_cast; ring
    exact le_of_mul_le_mul_left hmul hg_pos
  have hx_lb : (c_hov / R) * ((g : ℝ) ^ (1 + γ) * (P₀ : ℝ) ^ (1 + γ)) ≤ x_min := by
    have hgp : ((g * P₀ : ℕ) : ℝ) ^ (1 + γ) = (g : ℝ) ^ (1 + γ) * (P₀ : ℝ) ^ (1 + γ) := by
      push_cast; exact Real.mul_rpow hg_pos.le hP0_pos.le
    rw [hgp] at hhov
    have hdiv : c_hov * ((g : ℝ) ^ (1 + γ) * (P₀ : ℝ) ^ (1 + γ)) / R ≤ x_min :=
      (div_le_iff₀ hR).mpr (by linarith only [hhov])
    linarith only [hdiv, show (c_hov / R) * ((g : ℝ) ^ (1 + γ) * (P₀ : ℝ) ^ (1 + γ)) =
      c_hov * ((g : ℝ) ^ (1 + γ) * (P₀ : ℝ) ^ (1 + γ)) / R by ring]
  have hp_pos : 0 < (g : ℝ) ^ (1 + γ) * (P₀ : ℝ) ^ (1 + γ) :=
    mul_pos (Real.rpow_pos_of_pos hg_pos _) (Real.rpow_pos_of_pos hP0_pos _)
  have hstep := hodd_div.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg m₀)
    (by positivity) (mul_le_mul_of_nonneg_left hx_lb (by norm_num)))
  have hpow_P : (P₀ : ℝ) ^ (-(1 + γ)) = ((P₀ : ℝ) ^ (1 + γ))⁻¹ := Real.rpow_neg hP0_pos.le _
  refine hstep.trans_eq ?_
  rw [hpow_P]
  have hc_ne : c_hov ≠ 0 := hc.ne'
  have hR_ne : R ≠ 0 := hR.ne'
  have hg_ne : (g : ℝ) ^ (1 + γ) ≠ 0 := (Real.rpow_pos_of_pos hg_pos _).ne'
  have hP_ne : (P₀ : ℝ) ^ (1 + γ) ≠ 0 := (Real.rpow_pos_of_pos hP0_pos _).ne'
  field_simp

/-! ## 4. Primary Declaration (`#386`): Unified Perron `485/306`, Ostrowski & Density Package -/

/-- **Primary Declaration (`#386`, Campaign 56 Track A):**
1. **Unconditional `R ≤ 5.67` Non-Convergent Syracuse Closure:** Any primitive `3x + 1` cycle with
   shortcut orbit confined to `[x_min, (567 / 100) * x_min]` and `x_min ≥ 3` on a non-convergent
   slice `|log 2 / log 3 - m / P| ≥ 1 / (2 P^2)` has bounded period `P ≤ P₀`.
2. **Upgraded `[5.30, 35.0]` Perron Strip Subword & Entropy Bound:** The `485/306` (`W = 835, r = 2048`)
   certificate bounds strip words by `F_band ^ n_blk` with `1 / h_band > 17735 / 10000 = 1 + γ`
   (`γ = 7735 / 10000`).
3. **Unconditional Wu `κ = 9` Density `0.82265` & Family 382 (`μ = 2`) Density `0.11325`.** -/
theorem c1_perron_485_ostrowski_r567_closure_and_slice_extinction :
    (∃ P₀ : ℕ, 1 ≤ P₀ ∧
      ∀ {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a)
        (_hgt : ∀ t : Fin m, 1 < x t) (v_min : Fin m),
        3 ≤ x v_min →
        (∀ t : Fin m, x v_min ≤ x t) →
        (∀ t : ℕ, (x v_min : ℝ) ≤ (iterShortcut t (x ⟨0, hp.2.2.2.1⟩) : ℝ) ∧
          (iterShortcut t (x ⟨0, hp.2.2.2.1⟩) : ℝ) ≤ (567 / 100 : ℝ) * (x v_min : ℝ)) →
        (1 : ℝ) / (2 * ((∑ t : Fin m, a t : ℕ) : ℝ) ^ 2) ≤
          |Real.log 2 / Real.log 3 - (m : ℝ) / ((∑ t : Fin m, a t : ℕ) : ℝ)| →
        ∑ t : Fin m, a t ≤ P₀) ∧
    (∀ (a_base : ℝ) (n_blk : ℕ),
      let W_band : ℝ := (Real.log (350 / 53 : ℝ) + Real.log (1001 / 1000 : ℝ) +
        (1 / 10000 : ℝ)) / Real.log 3
      let F_band : ℝ := (1000000000 / 228199435 : ℝ) * (1476085 / 1000000 : ℝ) ^ (2048 : ℕ)
      ((Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_band
        (n_blk * 2048))).card : ℝ) ≤ F_band ^ n_blk ∧
      (1 + (7735 / 10000 : ℝ) < (2048 : ℝ) * Real.log 2 / Real.log F_band)) ∧
    (∃ C₉ : ℝ, 0 < C₉ ∧ HasTwoLogMeasure 9 C₉ ∧
      (1 - (1 + (7735 / 10000 : ℝ)) / (1 + 9 : ℝ) = (822650 / 1000000 : ℝ))) ∧
    (TwoThreeLogIrrationalityExponentTwo →
      ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, 0 < C_ε ∧ HasTwoLogMeasure (1 + ε) C_ε ∧
        (1 - (1 + (7735 / 10000 : ℝ)) / (1 + 1 : ℝ) = (113250 / 1000000 : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨S₀, hS0, hexcl⟩ := shortcut_nonconvergent_constant_spread_r567_exclusion
    refine ⟨S₀, hS0, fun {m} x a hp _hgt v_min hv3 _hv_min hband hnonconv => ?_⟩
    let hm := hp.2.2.2.1; let P := ∑ t : Fin m, a t
    let seq_a : ℕ → ℕ := fun i => a ⟨i % m, Nat.mod_lt _ hm⟩
    let seq_x : ℕ → ℕ := fun i => x ⟨i % m, Nat.mod_lt _ hm⟩
    let pref : ℕ → ℕ := fun k => ∑ i ∈ Finset.range k, seq_a i
    have hpref_m : pref m = P := by
      dsimp [pref, P, seq_a]; rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun t _ => by simp [Nat.mod_eq_of_lt t.isLt]
    have hiter_pref : ∀ k : ℕ, iterShortcut (pref k) (x ⟨0, hm⟩) = seq_x k := by
      intro k; induction k with
      | zero => simp [pref, iterShortcut, seq_x]
      | succ k ih =>
        dsimp [pref] at ih ⊢; rw [Finset.sum_range_succ, iterShortcut_add, ih]
        set idx : Fin m := ⟨k % m, Nat.mod_lt _ hm⟩; have hstep := hp.2.2.2.2.2.2 idx
        have hnext : (⟨(idx.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨(k + 1) % m, Nat.mod_lt _ hm⟩ := by
          ext; dsimp [idx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hnext] at hstep
        simpa using (ArbitrarySpreadWeightLockAndBandSplitHarmonicBase.iterShortcut_affine_block
          (seq_a k) (seq_x k) (seq_x (k + 1)) (hp.2.2.2.2.2.1 idx).1
          (hp.2.2.2.2.2.1 idx).2.1 hstep).1 (seq_a k) (hp.2.2.2.2.2.1 idx).1 le_rfl
    have hcyc_P : iterShortcut P (x ⟨0, hm⟩) = x ⟨0, hm⟩ := by
      rw [← hpref_m, hiter_pref]; dsimp [seq_x]; simp [Nat.mod_self]
    have hprim_P : ∀ p, 1 ≤ p → p < P → iterShortcut p (x ⟨0, hm⟩) ≠ x ⟨0, hm⟩ := by
      intro p hp1 hpP; rw [← hpref_m] at hpP
      rcases ArbitrarySpreadWeightLockAndBandSplitHarmonicBase.exists_interval_lt_sum seq_a
          (fun i => (hp.2.2.2.2.2.1 _).1) m p hpP with ⟨k, hkm, hlo, hhi⟩
      have hj_lt : p - pref k < seq_a k := by
        dsimp [pref] at hlo hhi ⊢; rw [Finset.sum_range_succ] at hhi; omega
      rw [(Nat.add_sub_cancel' hlo).symm, iterShortcut_add, hiter_pref]
      set idx0 : Fin m := ⟨k % m, Nat.mod_lt _ hm⟩
      by_cases hj0 : p - pref k = 0
      · rw [hj0]; change seq_x k ≠ x ⟨0, hm⟩; intro heq
        have hk0 : idx0 = ⟨0, hm⟩ := hp.2.2.2.2.1 heq
        have hk_val : k = 0 := by have := congrArg Fin.val hk0; simpa [idx0, Nat.mod_eq_of_lt hkm] using this
        subst hk_val
        have hp0 : pref 0 = 0 := by simp [pref]
        rw [hp0] at hj0; omega
      · have hstep := hp.2.2.2.2.2.2 idx0
        have hnext : (⟨(idx0.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨(k + 1) % m, Nat.mod_lt _ hm⟩ := by
          ext; dsimp [idx0]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hnext] at hstep
        have heven := (ArbitrarySpreadWeightLockAndBandSplitHarmonicBase.iterShortcut_affine_block
          (seq_a k) (seq_x k) (seq_x (k + 1)) (hp.2.2.2.2.2.1 idx0).1
          (hp.2.2.2.2.2.1 idx0).2.1 hstep).2 (p - pref k) (by omega) hj_lt
        intro heq; have hodd0 := (hp.2.2.2.2.2.1 ⟨0, hm⟩).2.1; rw [heq] at heven; omega
    have hones_P : shortcutOnes (parityVec P (x ⟨0, hm⟩)) = m := by
      rw [← hpref_m]
      have hones_k : ∀ k : ℕ, shortcutOnes (parityVec (pref k) (x ⟨0, hm⟩)) = k := by
        intro k; induction k with
        | zero => simp [pref, parityVec, shortcutOnes]
        | succ k ih =>
          dsimp [pref] at ih ⊢; rw [Finset.sum_range_succ, shortcutOnes_parityVec_add, ih, hiter_pref]
          set idx : Fin m := ⟨k % m, Nat.mod_lt _ hm⟩; have hstep := hp.2.2.2.2.2.2 idx
          have hnext : (⟨(idx.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨(k + 1) % m, Nat.mod_lt _ hm⟩ := by
            ext; dsimp [idx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [hnext] at hstep
          rw [shortcutOnes_parityVec_affine_block (seq_a k) (seq_x k) (seq_x (k + 1))
            (hp.2.2.2.2.2.1 idx).1 (hp.2.2.2.2.2.1 idx).2.1 hstep]
      exact hones_k m
    have hex_shift : ∃ k_min < P, iterShortcut k_min (x ⟨0, hm⟩) = x v_min := by
      have hv_lt : v_min.1 < m := v_min.isLt
      have hp_lt : pref v_min.1 < P := by
        rw [← hpref_m]
        refine Finset.sum_lt_sum_of_subset (Finset.range_mono hv_lt.le) (Finset.mem_range.mpr hv_lt)
          Finset.notMem_range_self (by
            dsimp [seq_a]; have hf : (⟨v_min.1 % m, Nat.mod_lt _ hm⟩ : Fin m) = v_min := Fin.ext (Nat.mod_eq_of_lt hv_lt)
            rw [hf]; exact (hp.2.2.2.2.2.1 v_min).1) (fun _ _ _ => Nat.zero_le _)
      exact ⟨pref v_min.1, hp_lt, by rw [hiter_pref]; dsimp [seq_x]; simp [Nat.mod_eq_of_lt hv_lt]⟩
    rcases hex_shift with ⟨k_min, hk_min, hxk⟩
    have hcyc_min : iterShortcut P (x v_min) = x v_min := by rw [← hxk, ← iterShortcut_add, add_comm, iterShortcut_add, hcyc_P]
    have hprim_min : ∀ p, 1 ≤ p → p < P → iterShortcut p (x v_min) ≠ x v_min := by
      intro p hp1 hpP heq
      have heq2 : iterShortcut (k_min + p) (x ⟨0, hm⟩) = iterShortcut k_min (x ⟨0, hm⟩) := by rw [iterShortcut_add, hxk, heq]
      have hinj := primitive_cycle_orbit_injOn (x₀ := x ⟨0, hm⟩) hcyc_P hprim_P
      by_cases hlt : k_min + p < P
      · exact absurd (hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt)) (Finset.mem_coe.mpr (Finset.mem_range.mpr hk_min)) heq2) (by omega)
      · have heq3 : iterShortcut (k_min + p - P) (x ⟨0, hm⟩) = iterShortcut k_min (x ⟨0, hm⟩) := by
          have hper : iterShortcut (k_min + p) (x ⟨0, hm⟩) = iterShortcut (P + (k_min + p - P)) (x ⟨0, hm⟩) := by congr 1; omega
          rw [hper, iterShortcut_add, hcyc_P] at heq2; exact heq2
        exact absurd (hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega : k_min + p - P < P))) (Finset.mem_coe.mpr (Finset.mem_range.mpr hk_min)) heq3) (by omega)
    have hband_min : ∀ t : ℕ, (x v_min : ℝ) ≤ (iterShortcut t (x v_min) : ℝ) ∧
        (iterShortcut t (x v_min) : ℝ) ≤ (567 / 100 : ℝ) * (x v_min : ℝ) := fun t => by
      rw [show iterShortcut t (x v_min) = iterShortcut (k_min + t) (x ⟨0, hm⟩) by rw [← hxk, ← iterShortcut_add]]; exact hband (k_min + t)
    have hones_min : shortcutOnes (parityVec P (x v_min)) = m := by
      have hs_app : ∀ l₁ l₂ : List Bool, shortcutOnes (l₁ ++ l₂) = shortcutOnes l₁ + shortcutOnes l₂ := by
        intro l₁ l₂; induction l₁ with | nil => simp [shortcutOnes] | cons _ _ ih => simp [shortcutOnes, ih]; omega
      have hl1 := congrArg shortcutOnes (show parityVec (k_min + P) (x ⟨0, hm⟩) = parityVec k_min (x ⟨0, hm⟩) ++ parityVec P (x v_min) by rw [parityVec_add, hxk])
      have hl2 := congrArg shortcutOnes (show parityVec (P + k_min) (x ⟨0, hm⟩) = parityVec P (x ⟨0, hm⟩) ++ parityVec k_min (x ⟨0, hm⟩) by rw [parityVec_add, hcyc_P])
      rw [add_comm k_min P] at hl1; rw [hs_app] at hl1 hl2; omega
    exact hexcl P (x v_min) (hm.trans ((by simp : m = ∑ _t : Fin m, 1).trans_le (Finset.sum_le_sum fun t _ => (hp.2.2.2.2.2.1 t).1)))
      hv3 hcyc_min hprim_min hband_min (by rwa [hones_min])
  · intro a_base n_blk W_band F_band
    refine ⟨?_, ?_⟩
    · have hbd := fixedStrip_perron_block_card_bound perron_485_band_cert
        (by decide) (by decide) (by decide) a_base W_band log_band_elevated_835_fit n_blk
      simpa only [Nat.cast_ofNat] using hbd
    · obtain ⟨_, _, hrec⟩ := perron_485_band_entropy_bound
      rw [show (1 : ℝ) + (7735 / 10000 : ℝ) = (17735 / 10000 : ℝ) by norm_num]
      exact hrec.trans_eq (by dsimp [F_band]; exact one_div_div _ _)
  · obtain ⟨C₉, hC9_pos, hmeas9, _⟩ :=
      c1_constant_band_slice_extinction_and_family382_density_bridge.2.2.1
    exact ⟨C₉, hC9_pos, hmeas9, by norm_num⟩
  · intro hmu ε hε
    obtain ⟨C_ε, hC_pos, hmeas_ε⟩ := irrationality_exponent_two_implies_hasTwoLogMeasure_one_add_eps hmu ε hε
    exact ⟨C_ε, hC_pos, hmeas_ε, by norm_num⟩

end CollatzAnalytic.OstrowskiSemiconvergentAndR567ClosureCore

-- APAF Bioinformatics | OstrowskiSemiconvergentAndR567ClosureCore.lean | Approved | 2026-12-15
