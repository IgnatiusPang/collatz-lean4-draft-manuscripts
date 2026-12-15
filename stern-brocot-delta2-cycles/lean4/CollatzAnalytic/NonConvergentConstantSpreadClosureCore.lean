/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.LegendreNonConvergentSpreadBase
import CollatzAnalytic.TubeTransferR545Cert
import CollatzAnalytic.UniformSpreadCycleExclusion

/-!
# Non-Convergent Constant-Spread Closure (`R = 5.45`, Declaration `#383`)

Unifies Legendre's `1 / (2 P^2)` continued-fraction non-convergent quadratic ceiling
(`LegendreNonConvergentSpreadBase`) with the kernel-checked `65/41` `R = 5.45` (`W = 101, r = 64`)
transfer-matrix certificate (`TubeTransferR545Cert`) to unconditionally eliminate all large-period
non-convergent `m / P` slices (`|log 2 / log 3 - m / P| ≥ 1 / (2 P^2)`) with constant shortcut
spread `≤ 109 / 20 = 5.45`.
-/

namespace CollatzAnalytic.NonConvergentConstantSpreadClosureCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase
open CollatzAnalytic.SpitzerBallotCore
open CollatzAnalytic.LegendreNonConvergentSpreadBase
open CollatzAnalytic.TubeTransferR545Cert

/-! ## 1. Auxiliary Bounds: `hfit` for `W = 101` & Bucket Pigeonhole -/

private lemma h65_alpha_err_lt :
    |((24 + 41 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 11 / 1000 := by
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl2_lo : (693147180 / 1000000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < (693147181 / 1000000000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hl3_lo : (1098612288 / 1000000000 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hl3_hi : Real.log 3 < (1098612289 / 1000000000 : ℝ) := by linarith [Real.log_three_lt_d9]
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, mul_div_assoc', lt_div_iff₀ hl3_pos]
    push_cast; nlinarith
  · rw [sub_lt_iff_lt_add, mul_div_assoc', div_lt_iff₀ hl3_pos]
    push_cast; nlinarith

private lemma log_band_r545_fit :
    ((24 + 41 : ℕ) : ℝ) * ((Real.log (109 / 20 : ℝ) + Real.log (1001 / 1000 : ℝ) +
      (1 / 10000 : ℝ)) / Real.log 3) +
      (64 : ℝ) * |((24 + 41 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < (101 + 1 : ℝ) := by
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h109_pow : (109109 : ℕ) ^ 20 < (3 : ℕ) ^ 31 * (20000 : ℕ) ^ 20 := by decide +kernel
  have hlog_mul : Real.log (109 / 20 : ℝ) + Real.log (1001 / 1000 : ℝ) = Real.log (109109 / 20000 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hlog_lt : Real.log (109109 / 20000 : ℝ) < (31 / 20 : ℝ) * Real.log 3 := by
    have hpow_r : (109109 : ℝ) ^ (20 : ℕ) < (3 : ℝ) ^ (31 : ℕ) * (20000 : ℝ) ^ (20 : ℕ) := by
      have hc := (Nat.cast_lt (α := ℝ)).mpr h109_pow
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
    have hl := Real.log_lt_log (by positivity) hpow_r
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hl
    rw [Real.log_div (by norm_num) (by norm_num)]
    push_cast at hl
    linarith
  have hratio_lt : (Real.log (109 / 20 : ℝ) + Real.log (1001 / 1000 : ℝ) + (1 / 10000 : ℝ)) / Real.log 3 <
      (31 / 20 : ℝ) + (1 / 10000 : ℝ) := by
    rw [hlog_mul, div_lt_iff₀ hl3_pos]
    have hl3_gt1 : 1 < Real.log 3 := by linarith [Real.log_three_gt_d9]
    nlinarith
  have herr := h65_alpha_err_lt
  push_cast
  nlinarith

private lemma pow_two_ge_linear_step :
    ∀ k : ℕ, 23 ≤ k → 4 * (2 * k + 67) * 10000 ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact by decide +kernel
  | succ m hm ih =>
    have hstep : 4 * (2 * (m + 1) + 67) * 10000 ≤
        4 * (2 * m + 67) * 10000 + 4 * (2 * m + 67) * 10000 := by linarith only []
    rw [pow_succ, mul_two]
    exact hstep.trans (Nat.add_le_add ih ih)

private lemma nat_clog_two_growth_bound :
    ∀ n : ℕ, 46 ≤ n → 4 * (n + 65) * 10000 ≤ 2 ^ (n / 2) := by
  intro n hn
  have h1 := pow_two_ge_linear_step (n / 2) (Nat.le_div_iff_mul_le (by decide) |>.mpr (by linarith only [hn]))
  have hmod : n % 2 < 2 := Nat.mod_lt n (by decide)
  have hdm : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  exact (by linarith only [hmod, hdm] : 4 * (n + 65) * 10000 ≤ 4 * (2 * (n / 2) + 67) * 10000).trans h1

lemma exists_bucket_dense_subset {α : Type*} (I : Finset α) (x_min M : ℕ) (f : α → ℕ)
    (hx : 1 ≤ x_min) (hM : 1 ≤ M)
    (hf : ∀ a ∈ I, (x_min : ℝ) ≤ (f a : ℝ) ∧ (f a : ℝ) ≤ (1001 / 1000 : ℝ) ^ M * (x_min : ℝ)) :
    ∃ b : Fin M, (I.card : ℝ) ≤ (M : ℝ) *
      ((I.filter (fun a => (1001 / 1000 : ℝ) ^ b.1 * (x_min : ℝ) ≤ (f a : ℝ) ∧
        (f a : ℝ) ≤ (1001 / 1000 : ℝ) ^ (b.1 + 1) * (x_min : ℝ))).card : ℝ) := by
  have hx_pos : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast hx
  let B : Fin M → Finset α := fun b =>
    I.filter (fun a => (1001 / 1000 : ℝ) ^ b.1 * (x_min : ℝ) ≤ (f a : ℝ) ∧
      (f a : ℝ) ≤ (1001 / 1000 : ℝ) ^ (b.1 + 1) * (x_min : ℝ))
  have hcover : I ⊆ Finset.univ.biUnion B := by
    intro a ha
    have hfa := hf a ha
    let S_b := Finset.univ.filter (fun b : Fin M => (1001 / 1000 : ℝ) ^ b.1 * (x_min : ℝ) ≤ (f a : ℝ))
    have h0_mem : (⟨0, hM⟩ : Fin M) ∈ S_b := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa using hfa.1
    obtain ⟨b_max, hb_mem, hb_ge⟩ := S_b.exists_max_image (fun b => b.1) ⟨_, h0_mem⟩
    refine Finset.mem_biUnion.mpr ⟨b_max, Finset.mem_univ _, Finset.mem_filter.mpr ⟨ha, (Finset.mem_filter.mp hb_mem).2, ?_⟩⟩
    by_cases htop : b_max.1 + 1 = M
    · rw [htop]; exact hfa.2
    · have hnext_lt : b_max.1 + 1 < M := by omega
      by_contra hgt
      have hgt_le : (1001 / 1000 : ℝ) ^ (b_max.1 + 1) * (x_min : ℝ) ≤ (f a : ℝ) := le_of_not_ge hgt
      have hnxt_mem : (⟨b_max.1 + 1, hnext_lt⟩ : Fin M) ∈ S_b :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt_le⟩
      have hcontr := hb_ge ⟨b_max.1 + 1, hnext_lt⟩ hnxt_mem
      dsimp at hcontr
      omega
  have hsum_ge : I.card ≤ ∑ b : Fin M, (B b).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  by_contra hlt_all
  push Not at hlt_all
  have hsum_r : (∑ b : Fin M, ((B b).card : ℝ)) < (I.card : ℝ) := by
    calc (∑ b : Fin M, ((B b).card : ℝ))
        < ∑ _b : Fin M, (I.card : ℝ) / (M : ℝ) := by
            refine Finset.sum_lt_sum ?_ ⟨⟨0, hM⟩, Finset.mem_univ _, ?_⟩
            · intro b _; exact ((lt_div_iff₀' hM_pos).mpr (hlt_all b)).le
            · exact (lt_div_iff₀' hM_pos).mpr (hlt_all ⟨0, hM⟩)
      _ = (M : ℝ) * ((I.card : ℝ) / (M : ℝ)) := by simp
      _ = (I.card : ℝ) := mul_div_cancel₀ _ hM_pos.ne'
  have hsum_le_r : (I.card : ℝ) ≤ ∑ b : Fin M, ((B b).card : ℝ) := by exact_mod_cast hsum_ge
  linarith

/-! ## 2. Unconditional `R = 5.45` Non-Convergent Closure (`#383`) -/

private lemma r545_bucket_inFixedStrip {x_min y₀ k b : ℕ}
    (hx : 1 ≤ x_min) (hsmall : (k : ℝ) / (3 * (x_min : ℝ)) ≤ 1 / 10000)
    (horbit : ∀ j ≤ k, (x_min : ℝ) ≤ (iterShortcut j y₀ : ℝ) ∧
      (iterShortcut j y₀ : ℝ) ≤ (109 / 20 : ℝ) * (x_min : ℝ))
    (hb_lo : (1001 / 1000 : ℝ) ^ b * (x_min : ℝ) ≤ (y₀ : ℝ))
    (hb_hi : (y₀ : ℝ) ≤ (1001 / 1000 : ℝ) ^ (b + 1) * (x_min : ℝ)) :
    let a_base : ℝ := -(((b + 1 : ℕ) : ℝ) * Real.log (1001 / 1000) +
      (k : ℝ) / (3 * (x_min : ℝ))) / Real.log 3
    let W_strip : ℝ := (Real.log (109 / 20 : ℝ) + Real.log (1001 / 1000 : ℝ) +
      (1 / 10000 : ℝ)) / Real.log 3
    inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip k
      (fun i : Fin k => wordAt (parityVec k y₀) i.1) := by
  intro a_base W_strip t ht
  have hs := shortcut_orbit_bucket_inFixedStrip (R := 109 / 20) hx (by norm_num) horbit hb_lo hb_hi t ht
  refine ⟨hs.1, ?_⟩
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hW_le : (Real.log (109 / 20 : ℝ) + Real.log (1001 / 1000 : ℝ) +
      (k : ℝ) / (3 * (x_min : ℝ))) / Real.log 3 ≤ W_strip :=
    div_le_div_of_nonneg_right (by linarith) hl3_pos.le
  linarith [hs.2, hW_le]

lemma parityVec_eq_of_wordAt_eq :
    ∀ (k a b : ℕ),
      (∀ i : Fin k, wordAt (parityVec k a) i.1 = wordAt (parityVec k b) i.1) →
      parityVec k a = parityVec k b := by
  intro k
  induction k with
  | zero => intro a b _; rfl
  | succ k ih =>
    intro a b heq
    have h0 := heq ⟨0, Nat.succ_pos k⟩
    rw [wordAt_parityVec (k + 1) a 0 (Nat.succ_pos k),
      wordAt_parityVec (k + 1) b 0 (Nat.succ_pos k)] at h0
    simp only [iterShortcut] at h0
    have htail : parityVec k (shortcutStep a) = parityVec k (shortcutStep b) := by
      refine ih (shortcutStep a) (shortcutStep b) fun j => ?_
      have hj := heq ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
      rw [wordAt_parityVec (k + 1) a (j.1 + 1) (Nat.succ_lt_succ j.2),
        wordAt_parityVec (k + 1) b (j.1 + 1) (Nat.succ_lt_succ j.2)] at hj
      rw [wordAt_parityVec k (shortcutStep a) j.1 j.2,
        wordAt_parityVec k (shortcutStep b) j.1 j.2]
      simpa [iterShortcut] using hj
    change (a % 2 == 1) :: parityVec k (shortcutStep a) = (b % 2 == 1) :: parityVec k (shortcutStep b)
    exact congrArg₂ List.cons h0 htail

private lemma exists_r545_S0_bound (F : ℕ) :
    ∃ S₀ : ℕ, 2 ^ 25 ≤ S₀ ∧ ∀ S : ℕ, S₀ < S →
      2 ^ 25 ≤ S ∧ (2000 * (F : ℝ) * (8 : ℝ) ^ (2971 / 6016 : ℝ)) < (S : ℝ) ^ (37 / 3008 : ℝ) := by
  let C_fin : ℝ := 2000 * (F : ℝ) * (8 : ℝ) ^ (2971 / 6016 : ℝ)
  have hC_nn : 0 ≤ C_fin := by positivity
  refine ⟨max (2 ^ 25) (Nat.ceil (C_fin ^ (3008 / 37 : ℝ)) + 1), le_max_left _ _, fun S hS => ?_⟩
  refine ⟨(le_max_left _ _).trans hS.le, ?_⟩
  have hlt : Nat.ceil (C_fin ^ (3008 / 37 : ℝ)) < S :=
    Nat.lt_of_succ_le ((le_max_right _ _).trans hS.le)
  have hceil : C_fin ^ (3008 / 37 : ℝ) < (S : ℝ) := (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hlt)
  have hr := Real.rpow_lt_rpow (by positivity) hceil (by norm_num : (0 : ℝ) < 37 / 3008)
  rwa [← Real.rpow_mul hC_nn, show (3008 / 37 : ℝ) * (37 / 3008) = 1 by norm_num, Real.rpow_one] at hr

/-- Unconditional `R = 5.45` (`109 / 20`) Legendre non-convergent exclusion for shortcut cycles:
only finitely many periods `S ≤ S₀` can realise a constant-spread `≤ 5.45` cycle on non-convergent
slices `|log 2 / log 3 - m / S| ≥ 1 / (2 S^2)`. -/
theorem shortcut_nonconvergent_constant_spread_r545_exclusion :
    ∃ S₀ : ℕ, 1 ≤ S₀ ∧
      ∀ (S x_min : ℕ), 1 ≤ S → 3 ≤ x_min →
        iterShortcut S x_min = x_min →
        (∀ p : ℕ, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
        (∀ t : ℕ, (x_min : ℝ) ≤ (iterShortcut t x_min : ℝ) ∧
          (iterShortcut t x_min : ℝ) ≤ (109 / 20 : ℝ) * (x_min : ℝ)) →
        (1 : ℝ) / (2 * (S : ℝ) ^ 2) ≤
          |Real.log 2 / Real.log 3 - (shortcutOnes (parityVec S x_min) : ℝ) / (S : ℝ)| →
        S ≤ S₀ := by
  let F : ℕ := 3265173504
  obtain ⟨_, hh_lt, _, _, _⟩ := tube_65_41_w101_entropy_rate_bound
  have hF_bound : (F : ℝ) < ((2 : ℝ) ^ (64 : ℕ)) ^ (2971 / 6016 : ℝ) := by
    have hF_pos : (0 : ℝ) < (F : ℝ) := by norm_num [F]
    have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [← Real.log_lt_log_iff hF_pos (by positivity), Real.log_rpow (by positivity), Real.log_pow]
    rw [div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 64) hl2_pos)] at hh_lt
    push_cast at hh_lt ⊢
    linarith only [hh_lt]
  obtain ⟨S₀, hS0_ge, hS0_prop⟩ := exists_r545_S0_bound F
  refine ⟨S₀, (Nat.one_le_pow 25 2 (by decide)).trans hS0_ge, fun S x_min hS hx3 hcyc hprim hband hnonconv => ?_⟩
  by_contra hgt_S₀
  obtain ⟨hS_ge25, hS_gt_C⟩ := hS0_prop S (Nat.lt_of_not_ge hgt_S₀)
  have hinj_orbit := primitive_cycle_orbit_injOn (x₀ := x_min) hcyc hprim
  have hx3_r : (3 : ℝ) ≤ (x_min : ℝ) := by simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hx3
  have hS_le_6x : S ≤ 6 * x_min := by
    have hsub : (Finset.range S).image (fun t => iterShortcut t x_min) ⊆ Finset.Icc 1 (6 * x_min) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
      have ht := hband t
      have h1 : 1 ≤ iterShortcut t x_min :=
        (Nat.cast_le (α := ℝ)).mp (by simpa only [Nat.cast_one] using (by linarith only [ht.1, hx3_r] : (1 : ℝ) ≤ (iterShortcut t x_min : ℝ)))
      have h6 : iterShortcut t x_min ≤ 6 * x_min :=
        (Nat.cast_le (α := ℝ)).mp (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using (by linarith only [ht.2] : (iterShortcut t x_min : ℝ) ≤ 6 * (x_min : ℝ)))
      exact Finset.mem_Icc.mpr ⟨h1, h6⟩
    calc S = (Finset.range S).card := (Finset.card_range S).symm
      _ = ((Finset.range S).image (fun t => iterShortcut t x_min)).card := (Finset.card_image_of_injOn hinj_orbit).symm
      _ ≤ (Finset.Icc 1 (6 * x_min)).card := Finset.card_le_card hsub
      _ = 6 * x_min := by simp
  have hqcap := (shortcut_cycle_quadratic_xmin_cap hS (le_trans (by decide) hx3) hcyc
    (fun j => (Nat.cast_le (α := ℝ)).mp (hband j).1) hnonconv).2.2
  have hRx_lt_4S2 : (109 / 20 : ℝ) * (x_min : ℝ) < (4 : ℝ) * (S : ℝ) ^ 2 := by
    nlinarith only [hqcap]
  let n_blk : ℕ := (Nat.log 2 (4 * S ^ 2) + 1) / 64 + 1
  let k : ℕ := n_blk * 64
  have hlog_pos : 46 ≤ Nat.log 2 (4 * S ^ 2) := by
    have hS2_ge : 2 ^ 50 ≤ S ^ 2 :=
      (by rw [show (50 : ℕ) = 25 * 2 by rfl, pow_mul] : 2 ^ 50 = (2 ^ 25) ^ 2).symm.trans_le
        (Nat.pow_le_pow_left hS_ge25 2)
    have h2_46 : 2 ^ 46 ≤ 4 * S ^ 2 :=
      (Nat.pow_le_pow_right (by decide) (by decide : 46 ≤ 50)).trans
        (hS2_ge.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)))
    exact (Nat.le_log_iff_pow_le (by decide) (Nat.mul_pos (by decide) (pow_pos hS 2)).ne').mpr h2_46
  have hk_le : k ≤ Nat.log 2 (4 * S ^ 2) + 65 := by
    dsimp [k, n_blk]
    have hdm := Nat.div_mul_le_self (Nat.log 2 (4 * S ^ 2) + 1) 64
    linarith only [hdm]
  have htwo_log : 2 ^ (Nat.log 2 (4 * S ^ 2) / 2) ≤ 2 * S := by
    have hle := Nat.pow_log_le_self 2 (by positivity : 4 * S ^ 2 ≠ 0)
    have hdiv2 : (2 ^ (Nat.log 2 (4 * S ^ 2) / 2)) ^ 2 ≤ 2 ^ Nat.log 2 (4 * S ^ 2) := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ 2)
    nlinarith only [hle, hdiv2]
  have hk_small_nat : 2 * k * 10000 ≤ S := by
    have hgb := nat_clog_two_growth_bound _ hlog_pos
    have h4k : 4 * k * 10000 ≤ 2 * S := calc
      4 * k * 10000 ≤ 4 * (Nat.log 2 (4 * S ^ 2) + 65) * 10000 := by gcongr
      _ ≤ 2 ^ (Nat.log 2 (4 * S ^ 2) / 2) := hgb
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
  have h2k_gt : (109 / 20 : ℝ) * (x_min : ℝ) < (2 : ℝ) ^ k := by
    have hk_gt_log : Nat.log 2 (4 * S ^ 2) + 1 ≤ k := by
      dsimp [k, n_blk]; rw [add_mul, one_mul]
      exact (Nat.lt_div_mul_add (a := Nat.log 2 (4 * S ^ 2) + 1) (by decide : 0 < 64)).le
    have h4_lt : 4 * S ^ 2 < 2 ^ (Nat.log 2 (4 * S ^ 2) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) (4 * S ^ 2)
    have hlt_nat : 4 * S ^ 2 < 2 ^ k := h4_lt.trans_le (Nat.pow_le_pow_right (by decide) hk_gt_log)
    have hlt_r : (4 : ℝ) * (S : ℝ) ^ 2 < (2 : ℝ) ^ k := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := ℝ)).mpr hlt_nat
    exact hRx_lt_4S2.trans hlt_r
  have h2000 : (109 / 20 : ℝ) ≤ (1001 / 1000 : ℝ) ^ 2000 := by
    have h250 : (5 / 4 : ℝ) ≤ (1001 / 1000 : ℝ) ^ 250 :=
      (by norm_num : (5 / 4 : ℝ) ≤ 1 + (250 : ℕ) * (1 / 1000 : ℝ)).trans
        ((one_add_mul_le_pow (by norm_num) 250).trans_eq (by norm_num))
    exact (by norm_num : (109 / 20 : ℝ) ≤ (5 / 4 : ℝ) ^ (8 : ℕ)).trans
      ((pow_le_pow_left₀ (by norm_num) h250 8).trans_eq (by rw [← pow_mul]))
  have horbit_2000 : ∀ t ∈ Finset.range S,
      (x_min : ℝ) ≤ (iterShortcut t x_min : ℝ) ∧
      (iterShortcut t x_min : ℝ) ≤ (1001 / 1000 : ℝ) ^ 2000 * (x_min : ℝ) := fun t _ =>
    ⟨(hband t).1, (hband t).2.trans (mul_le_mul_of_nonneg_right h2000 (Nat.cast_nonneg x_min))⟩
  obtain ⟨b, hb_dense⟩ := exists_bucket_dense_subset (Finset.range S) x_min 2000
    (fun t => iterShortcut t x_min) (le_trans (by decide) hx3) (by decide) horbit_2000
  rw [Finset.card_range] at hb_dense
  let I_b := (Finset.range S).filter (fun t =>
    (1001 / 1000 : ℝ) ^ b.1 * (x_min : ℝ) ≤ (iterShortcut t x_min : ℝ) ∧
    (iterShortcut t x_min : ℝ) ≤ (1001 / 1000 : ℝ) ^ (b.1 + 1) * (x_min : ℝ))
  let mapWord : ℕ → (Fin k → Bool) := fun t i => wordAt (parityVec k (iterShortcut t x_min)) i.1
  have hinj_word : Set.InjOn mapWord (I_b : Set ℕ) := by
    intro t₁ ht1 t₂ ht2 heq
    have ht1_S : t₁ < S := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ht1)).1
    have ht2_S : t₂ < S := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ht2)).1
    have hpv : parityVec k (iterShortcut t₁ x_min) = parityVec k (iterShortcut t₂ x_min) :=
      parityVec_eq_of_wordAt_eq k _ _ fun i => congrFun heq i
    have hmod := parityVec_eq_imp_modEq k (iterShortcut t₁ x_min) (iterShortcut t₂ x_min) hpv
    have hdiff_lt : (iterShortcut t₁ x_min : ℝ) - (iterShortcut t₂ x_min : ℝ) < (2 : ℝ) ^ k ∧
        (iterShortcut t₂ x_min : ℝ) - (iterShortcut t₁ x_min : ℝ) < (2 : ℝ) ^ k := by
      have h1 := hband t₁; have h2 := hband t₂
      have hx1 : (1 : ℝ) ≤ (x_min : ℝ) := by exact_mod_cast (le_trans (by decide) hx3)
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
  let W_strip : ℝ := (Real.log (109 / 20 : ℝ) + Real.log (1001 / 1000 : ℝ) +
    (1 / 10000 : ℝ)) / Real.log 3
  have hW_nn : 0 ≤ W_strip := by
    have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have h1 : 0 ≤ Real.log (109 / 20 : ℝ) := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log (1001 / 1000 : ℝ) := Real.log_nonneg (by norm_num)
    dsimp [W_strip]; positivity
  have hmaps : Set.MapsTo mapWord (I_b : Set ℕ)
      (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip k) : Set _) := by
    intro t ht
    have htb := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    exact r545_bucket_inFixedStrip (le_trans (by decide) hx3) hk_small_r
      (fun j _ => by rw [← iterShortcut_add]; exact hband (t + j)) htb.2.1 htb.2.2
  have hI_card_le : I_b.card ≤
      (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip (n_blk * 64))).card :=
    Finset.card_le_card_of_injOn mapWord hmaps hinj_word
  have htube_bd := fixedStrip_block_card_bound (W := 101) (up := 24) (dn := 41) (r := 64)
    (by decide) (by decide) a_base W_strip hW_nn log_band_r545_fit n_blk
  rw [tube_65_41_w101_r64_cert.1] at htube_bd
  have hS_le_F : (S : ℝ) ≤ 2000 * (F : ℝ) ^ n_blk := by
    have hcard_r : (I_b.card : ℝ) ≤ (F : ℝ) ^ n_blk := by
      simpa only [Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr (hI_card_le.trans htube_bd)
    linarith only [hcard_r, hb_dense]
  have hpow_8S2 : ((2 : ℝ) ^ (64 * (n_blk - 1))) ≤ 8 * (S : ℝ) ^ 2 := by
    have h64_le : 64 * (n_blk - 1) ≤ Nat.log 2 (4 * S ^ 2) + 1 := by
      dsimp [n_blk]; rw [mul_comm]; exact Nat.div_mul_le_self _ 64
    have hnat1 : 2 ^ (64 * (n_blk - 1)) ≤ 2 ^ (Nat.log 2 (4 * S ^ 2) + 1) :=
      Nat.pow_le_pow_right (by decide) h64_le
    have hnat2 : 2 ^ Nat.log 2 (4 * S ^ 2) ≤ 4 * S ^ 2 :=
      Nat.pow_log_le_self 2 (Nat.mul_pos (by decide) (pow_pos hS 2)).ne'
    have hpow_succ : 2 ^ (Nat.log 2 (4 * S ^ 2) + 1) = 2 * 2 ^ Nat.log 2 (4 * S ^ 2) := by
      rw [pow_succ']
    have hnat : 2 ^ (64 * (n_blk - 1)) ≤ 8 * S ^ 2 :=
      hnat1.trans (hpow_succ.trans_le ((Nat.mul_le_mul_left 2 hnat2).trans_eq (by ring)))
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hnat
  have hFn_le : (F : ℝ) ^ (n_blk - 1) ≤ (8 * (S : ℝ) ^ 2) ^ (2971 / 6016 : ℝ) := by
    have hstep1 : (F : ℝ) ^ (n_blk - 1) ≤ (((2 : ℝ) ^ (64 : ℕ)) ^ (2971 / 6016 : ℝ)) ^ (n_blk - 1) :=
      pow_le_pow_left₀ (by positivity) hF_bound.le _
    have hstep2 : (((2 : ℝ) ^ (64 : ℕ)) ^ (2971 / 6016 : ℝ)) ^ (n_blk - 1) =
        ((2 : ℝ) ^ (64 * (n_blk - 1))) ^ (2971 / 6016 : ℝ) := by
      rw [← Real.rpow_natCast (((2 : ℝ) ^ (64 : ℕ)) ^ (2971 / 6016 : ℝ)),
        ← Real.rpow_mul (by positivity), mul_comm (2971 / 6016 : ℝ),
        Real.rpow_mul (by positivity), Real.rpow_natCast, ← pow_mul]
    rw [hstep2] at hstep1
    exact hstep1.trans (Real.rpow_le_rpow (by positivity) hpow_8S2 (by norm_num))
  have hS_le_contra : (S : ℝ) ≤ (2000 * (F : ℝ) * (8 : ℝ) ^ (2971 / 6016 : ℝ)) * (S : ℝ) ^ (2971 / 3008 : ℝ) := by
    have hn1 : n_blk = (n_blk - 1) + 1 := rfl
    have hFn_split : (F : ℝ) ^ n_blk = (F : ℝ) * (F : ℝ) ^ (n_blk - 1) := by
      conv_lhs => rw [hn1, pow_succ']
    have h8_split : (8 * (S : ℝ) ^ 2) ^ (2971 / 6016 : ℝ) =
        (8 : ℝ) ^ (2971 / 6016 : ℝ) * (S : ℝ) ^ (2971 / 3008 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_natCast (S : ℝ) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    calc (S : ℝ) ≤ 2000 * ((F : ℝ) * (F : ℝ) ^ (n_blk - 1)) := by rwa [← hFn_split]
      _ ≤ 2000 * ((F : ℝ) * ((8 * (S : ℝ) ^ 2) ^ (2971 / 6016 : ℝ))) := by gcongr
      _ = (2000 * (F : ℝ) * (8 : ℝ) ^ (2971 / 6016 : ℝ)) * (S : ℝ) ^ (2971 / 3008 : ℝ) := by
            rw [h8_split]; ring
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hS_pow_mul : (S : ℝ) = (S : ℝ) ^ (37 / 3008 : ℝ) * (S : ℝ) ^ (2971 / 3008 : ℝ) := by
    rw [← Real.rpow_add hS_pos, show (37 / 3008 : ℝ) + (2971 / 3008 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hS_pow_pos : 0 < (S : ℝ) ^ (2971 / 3008 : ℝ) := Real.rpow_pos_of_pos hS_pos _
  have hlt_S : (2000 * (F : ℝ) * (8 : ℝ) ^ (2971 / 6016 : ℝ)) * (S : ℝ) ^ (2971 / 3008 : ℝ) <
      (S : ℝ) ^ (37 / 3008 : ℝ) * (S : ℝ) ^ (2971 / 3008 : ℝ) :=
    mul_lt_mul_of_pos_right hS_gt_C hS_pow_pos
  linarith only [hS_le_contra, hS_pow_mul, hlt_S]

lemma shortcutOnes_parityVec_add (a b z : ℕ) :
    shortcutOnes (parityVec (a + b) z) =
      shortcutOnes (parityVec a z) + shortcutOnes (parityVec b (iterShortcut a z)) := by
  rw [parityVec_add]
  induction parityVec a z with
  | nil => simp [shortcutOnes]
  | cons hd tl ih => simp [shortcutOnes, ih]; omega

lemma shortcutOnes_parityVec_affine_block (a x y : ℕ) (ha : 1 ≤ a) (hx_odd : x % 2 = 1)
    (heq : 2 ^ a * y = 3 * x + 1) :
    shortcutOnes (parityVec a x) = 1 := by
  obtain ⟨hvals, hevens⟩ := ArbitrarySpreadWeightLockAndBandSplitHarmonicBase.iterShortcut_affine_block
    a x y ha hx_odd heq
  have ha1 : a = 1 + (a - 1) := by omega
  rw [ha1, shortcutOnes_parityVec_add]
  have h0 : shortcutOnes (parityVec 1 x) = 1 := by
    simp [parityVec, shortcutOnes, hx_odd]
  have hzero : ∀ k z : ℕ, (∀ j < k, z % 2 = 0 → True) →
      (∀ j < k, iterShortcut j z % 2 = 0) → shortcutOnes (parityVec k z) = 0 := by
    intro k
    induction k with
    | zero => intro _ _ _; simp [parityVec, shortcutOnes]
    | succ k ih =>
      intro z _ hzs
      have hz0 : z % 2 = 0 := hzs 0 (Nat.succ_pos k)
      have htail : ∀ j < k, iterShortcut j (shortcutStep z) % 2 = 0 := fun j hj =>
        hzs (j + 1) (by omega)
      simp [parityVec, shortcutOnes, show (z % 2 == 1) = false by simp; omega,
        ih (shortcutStep z) (fun _ _ _ => trivial) htail]
  have htail0 : shortcutOnes (parityVec (a - 1) (iterShortcut 1 x)) = 0 :=
    hzero (a - 1) (iterShortcut 1 x) (fun _ _ _ => trivial) fun j hj => by
      rw [← iterShortcut_add]
      exact hevens (1 + j) (by omega) (by omega)
  omega

/-- **Primary Declaration (`#383`, Campaign 55 Track A):**
For any primitive `3x + 1` Syracuse cycle `hp : IsPrimitiveAffineSyracuseCycle 1 m x a` (`∀ t, 1 < x t`)
whose shortcut trajectory remains inside constant spread `R ≤ 109 / 20 = 5.45` around `x v_min`,
only finitely many periods `P ≤ S₀` can realise a non-convergent slice
`|log 2 / log 3 - m / P| ≥ 1 / (2 P^2)`. -/
theorem c1_nonconvergent_constant_spread_r545_exclusion :
    ∃ P₀ : ℕ, 1 ≤ P₀ ∧
      ∀ {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a)
        (_hgt : ∀ t : Fin m, 1 < x t) (v_min : Fin m),
        3 ≤ x v_min →
        (∀ t : Fin m, x v_min ≤ x t) →
        (∀ t : ℕ, (x v_min : ℝ) ≤ (iterShortcut t (x ⟨0, hp.2.2.2.1⟩) : ℝ) ∧
          (iterShortcut t (x ⟨0, hp.2.2.2.1⟩) : ℝ) ≤ (109 / 20 : ℝ) * (x v_min : ℝ)) →
        (1 : ℝ) / (2 * ((∑ t : Fin m, a t : ℕ) : ℝ) ^ 2) ≤
          |Real.log 2 / Real.log 3 - (m : ℝ) / ((∑ t : Fin m, a t : ℕ) : ℝ)| →
        ∑ t : Fin m, a t ≤ P₀ := by
  obtain ⟨S₀, hS0, hexcl⟩ := shortcut_nonconvergent_constant_spread_r545_exclusion
  refine ⟨S₀, hS0, fun {m} x a hp hgt v_min hv3 hv_min hband hnonconv => ?_⟩
  let hm := hp.2.2.2.1
  let P := ∑ t : Fin m, a t
  let seq_a : ℕ → ℕ := fun i => a ⟨i % m, Nat.mod_lt _ hm⟩
  let seq_x : ℕ → ℕ := fun i => x ⟨i % m, Nat.mod_lt _ hm⟩
  let pref : ℕ → ℕ := fun k => ∑ i ∈ Finset.range k, seq_a i
  have hpref_m : pref m = P := by
    dsimp [pref, P, seq_a]
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun t _ => by simp [Nat.mod_eq_of_lt t.isLt]
  have hiter_pref : ∀ k : ℕ, iterShortcut (pref k) (x ⟨0, hm⟩) = seq_x k := by
    intro k
    induction k with
    | zero => simp [pref, iterShortcut, seq_x]
    | succ k ih =>
      dsimp [pref] at ih ⊢
      rw [Finset.sum_range_succ, iterShortcut_add, ih]
      set idx : Fin m := ⟨k % m, Nat.mod_lt _ hm⟩
      have hstep := hp.2.2.2.2.2.2 idx
      have hnext : (⟨(idx.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨(k + 1) % m, Nat.mod_lt _ hm⟩ := by
        ext; dsimp [idx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hnext] at hstep
      simpa using (ArbitrarySpreadWeightLockAndBandSplitHarmonicBase.iterShortcut_affine_block
        (seq_a k) (seq_x k) (seq_x (k + 1)) (hp.2.2.2.2.2.1 idx).1
        (hp.2.2.2.2.2.1 idx).2.1 hstep).1 (seq_a k) (hp.2.2.2.2.2.1 idx).1 le_rfl
  have hcyc_P : iterShortcut P (x ⟨0, hm⟩) = x ⟨0, hm⟩ := by
    rw [← hpref_m, hiter_pref]; dsimp [seq_x]; simp [Nat.mod_self]
  have hprim_P : ∀ p, 1 ≤ p → p < P → iterShortcut p (x ⟨0, hm⟩) ≠ x ⟨0, hm⟩ := by
    intro p hp1 hpP
    rw [← hpref_m] at hpP
    rcases ArbitrarySpreadWeightLockAndBandSplitHarmonicBase.exists_interval_lt_sum seq_a
        (fun i => (hp.2.2.2.2.2.1 _).1) m p hpP with ⟨k, hkm, hlo, hhi⟩
    have hj_lt : p - pref k < seq_a k := by
      dsimp [pref] at hlo hhi ⊢; rw [Finset.sum_range_succ] at hhi; omega
    rw [(Nat.add_sub_cancel' hlo).symm, iterShortcut_add, hiter_pref]
    set idx0 : Fin m := ⟨k % m, Nat.mod_lt _ hm⟩
    by_cases hj0 : p - pref k = 0
    · rw [hj0]; change seq_x k ≠ x ⟨0, hm⟩; intro heq
      have hk0 : idx0 = ⟨0, hm⟩ := hp.2.2.2.2.1 heq
      have hk_val : k = 0 := by
        have := congrArg Fin.val hk0; simpa [idx0, Nat.mod_eq_of_lt hkm] using this
      subst hk_val; have hp0 : pref 0 = 0 := by simp [pref]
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
      intro k
      induction k with
      | zero => simp [pref, parityVec, shortcutOnes]
      | succ k ih =>
        dsimp [pref] at ih ⊢
        rw [Finset.sum_range_succ, shortcutOnes_parityVec_add, ih, hiter_pref]
        set idx : Fin m := ⟨k % m, Nat.mod_lt _ hm⟩
        have hstep := hp.2.2.2.2.2.2 idx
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
  have hcyc_min : iterShortcut P (x v_min) = x v_min := by
    rw [← hxk, ← iterShortcut_add, add_comm, iterShortcut_add, hcyc_P]
  have hprim_min : ∀ p, 1 ≤ p → p < P → iterShortcut p (x v_min) ≠ x v_min := by
    intro p hp1 hpP heq
    have heq2 : iterShortcut (k_min + p) (x ⟨0, hm⟩) = iterShortcut k_min (x ⟨0, hm⟩) := by
      rw [iterShortcut_add, hxk, heq]
    have hinj := primitive_cycle_orbit_injOn (x₀ := x ⟨0, hm⟩) hcyc_P hprim_P
    by_cases hlt : k_min + p < P
    · have := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hk_min)) heq2
      omega
    · have heq3 : iterShortcut (k_min + p - P) (x ⟨0, hm⟩) = iterShortcut k_min (x ⟨0, hm⟩) := by
        have hper : iterShortcut (k_min + p) (x ⟨0, hm⟩) =
            iterShortcut (P + (k_min + p - P)) (x ⟨0, hm⟩) := by congr 1; omega
        rw [hper, iterShortcut_add, hcyc_P] at heq2; exact heq2
      have := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega : k_min + p - P < P)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hk_min)) heq3
      omega
  have hband_min : ∀ t : ℕ, (x v_min : ℝ) ≤ (iterShortcut t (x v_min) : ℝ) ∧
      (iterShortcut t (x v_min) : ℝ) ≤ (109 / 20 : ℝ) * (x v_min : ℝ) := fun t => by
    rw [show iterShortcut t (x v_min) = iterShortcut (k_min + t) (x ⟨0, hm⟩) by
      rw [← hxk, ← iterShortcut_add]]
    exact hband (k_min + t)
  have hones_min : shortcutOnes (parityVec P (x v_min)) = m := by
    have hs_app : ∀ l₁ l₂ : List Bool, shortcutOnes (l₁ ++ l₂) = shortcutOnes l₁ + shortcutOnes l₂ := by
      intro l₁ l₂; induction l₁ with | nil => simp [shortcutOnes] | cons _ _ ih => simp [shortcutOnes, ih]; omega
    have hl1 := congrArg shortcutOnes (show parityVec (k_min + P) (x ⟨0, hm⟩) =
        parityVec k_min (x ⟨0, hm⟩) ++ parityVec P (x v_min) by rw [parityVec_add, hxk])
    have hl2 := congrArg shortcutOnes (show parityVec (P + k_min) (x ⟨0, hm⟩) =
        parityVec P (x ⟨0, hm⟩) ++ parityVec k_min (x ⟨0, hm⟩) by rw [parityVec_add, hcyc_P])
    rw [add_comm k_min P] at hl1; rw [hs_app] at hl1 hl2; omega
  have hP1 : 1 ≤ P :=
    hm.trans ((by simp : m = ∑ _t : Fin m, 1).trans_le (Finset.sum_le_sum fun t _ => (hp.2.2.2.2.2.1 t).1))
  exact hexcl P (x v_min) hP1 hv3 hcyc_min hprim_min hband_min (by rwa [hones_min])

end CollatzAnalytic.NonConvergentConstantSpreadClosureCore

-- APAF Bioinformatics | NonConvergentConstantSpreadClosureCore.lean | Approved | 2026-12-15

