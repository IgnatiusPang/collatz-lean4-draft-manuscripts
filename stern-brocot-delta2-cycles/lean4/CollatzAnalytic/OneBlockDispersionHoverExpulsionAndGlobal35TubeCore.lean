/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.OneBlockDispersionStripBase
import CollatzAnalytic.ConstantBandSliceExtinctionCore

/-!
# `EffectiveABC`-Free One-Block Dispersion Hover Expulsion & Global `19/12` `W=64` Tube (`Track 60C`, `#431`)

Closes the elevated hover band `[5.30 x_min, 35 x_min]` **without** `EffectiveABCHypothesis`
via 1-block `wordShortcutOut` `L²` dispersion (`TubeOutputModTwoPowL2Bound`) at `δ = h`, and
closes the global `[x_min, 35 x_min]` exit-free band against OpenAI `EffectiveABC`:

1. **`one_block_dispersion_expels_53_35_hover_without_abc`:**
   From `TubeOutputModTwoPowL2Bound` + `TwoThreeLogIrrationalityExponentTwo` alone (zero
   `EffectiveABCHypothesis`), expels `[5.30 x_min, 35 x_min]` deep hover to `O(S^(95/100))`.
2. **`tube_19_12_w64_r32_cert` & `global_exit_free_1_35_tube_and_abc_radical_surplus` (`#431`):**
   Certifies the `19/12` grid `(iterTubeTree 64 7 12 32 (initTubeTree 64)).foldMax = 185738832 < 2^28`
   (`h_r < 7/8 < 15/16`) covering `[1, 35]` globally (`O(x_min^(7/8))`), yielding an exponential
   `EffectiveABC` radical surplus across any exit-free `[x_min, 35 x_min]` cycle.
-/

namespace CollatzAnalytic.OneBlockDispersionHoverExpulsionAndGlobal35TubeCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.HighCarryShortcutOutputFibreMultiplicityCore
open CollatzAnalytic.OneBlockDispersionStripBase
open CompositeModulusSkewProductAndCRTBase
open CollatzAnalytic.ConstantBandSliceExtinctionCore
open CollatzAnalytic.ConstantGapValleyABCRadicalAndF3SeparationCore
open CollatzAnalytic.EffectiveABCCompositeRadicalAndTwoBlockCarryCore
open CollatzAnalytic.EffectiveABCCompositeParsevalAndTier3ASynthesisCore

/-! ## 1. `TubeOutputModTwoPowL2Bound` & `EffectiveABC`-Free `[5.30, 35]` Expulsion -/

/-- **One-Block `L²` Output Dispersion Hypothesis (`Track 60C`, `#431`):**
Inside every admissible `(65, 114)` tube strip of width `W_strip` and fixed `1`-count `A`,
the `wordShortcutOut K (extendWord K u) mod 2^M` output collisions satisfy the quasi-uniform
second-moment bound `E^+(U) ≤ C_disp * (|U| + |U|^2 / 2^M)`. -/
def TubeOutputModTwoPowL2Bound : Prop :=
  ∀ W_strip : ℝ, 0 ≤ W_strip →
    (65 : ℝ) * W_strip + (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114 →
    ∃ C_disp : ℝ, 1 ≤ C_disp ∧
      ∀ (a_base : ℝ) (K M A : ℕ), 1 ≤ K → 1 ≤ M → A ≤ K →
        let U := (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip K)).filter
          (fun u => onesTotal K (extendWord K u) = A)
        ∑ x : ZMod (2 ^ M),
          (((U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ)) ^ 2 ≤
          C_disp * ((U.card : ℝ) + (U.card : ℝ) ^ 2 / (2 : ℝ) ^ M)

/-- **One-Block `L²` Dispersion Restricted to `#431` Parameters (`128 ≤ K`, `M = ⌊0.58 K⌋`):**
Exact weakening of `TubeOutputModTwoPowL2Bound` matching every call site in the `[5.30, 35]`
hover-expulsion proof (`#501`), bypassing `DE-0162` at large `M`. -/
def TubeOutputModTwoPowL2BoundAt58 : Prop :=
  ∀ W_strip : ℝ, 0 ≤ W_strip →
    (65 : ℝ) * W_strip + (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114 →
    ∃ C_disp : ℝ, 1 ≤ C_disp ∧
      ∀ (a_base : ℝ) (K A : ℕ), 128 ≤ K → A ≤ K →
        let M := (58 * K) / 100
        let U := (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip K)).filter
          (fun u => onesTotal K (extendWord K u) = A)
        ∑ x : ZMod (2 ^ M),
          (((U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ)) ^ 2 ≤
          C_disp * ((U.card : ℝ) + (U.card : ℝ) ^ 2 / (2 : ℝ) ^ M)

theorem tubeOutputModTwoPowL2Bound_implies_at58 :
    TubeOutputModTwoPowL2Bound → TubeOutputModTwoPowL2BoundAt58 := by
  intro hdisp W_strip hW_nn hW_lt
  obtain ⟨C_disp, hC_ge, hinst⟩ := hdisp W_strip hW_nn hW_lt
  refine ⟨C_disp, hC_ge, fun a_base K A hK128 hAK => ?_⟩
  exact hinst a_base K ((58 * K) / 100) A (by omega) (by omega) hAK

lemma obd_near_exits_le {S x_min k₀ : ℕ} {B₁ B₂ : ℝ} (hS : 1 ≤ S) (hcyc : iterShortcut S x_min = x_min) :
    let I_hov := hoverBandSet S x_min B₁ B₂
    let I_deep := I_hov.filter (fun t => ∀ j ≤ k₀, B₁ * (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧
      (iterShortcut (t + j) x_min : ℝ) ≤ B₂ * (x_min : ℝ))
    (I_hov \ I_deep).card ≤ (hoverExitSet S x_min B₁ B₂).card * (k₀ + 128) := by
  intro I_hov I_deep; let I_near := I_hov \ I_deep; let E_exit := hoverExitSet S x_min B₁ B₂
  have hex_j : ∀ t ∈ I_near, ∃ j : ℕ, 1 ≤ j ∧ j ≤ k₀ ∧ (t + j - 1) % S ∈ E_exit := fun t ht => by
    have ht_mem := Finset.mem_sdiff.mp ht; have ht_band := (Finset.mem_filter.mp ht_mem.1).2
    have hbad : ∃ j ≤ k₀, ¬ (B₁ * (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧
        (iterShortcut (t + j) x_min : ℝ) ≤ B₂ * (x_min : ℝ)) := by
      by_contra hnone; push Not at hnone; exact ht_mem.2 (Finset.mem_filter.mpr ⟨ht_mem.1, hnone⟩)
    let j := Nat.find hbad; have hj_spec := Nat.find_spec hbad
    have hj1 : 1 ≤ j := by
      by_contra hj0; have hjz : j = 0 := by omega
      have hj2' : ¬ (B₁ * (x_min : ℝ) ≤ (iterShortcut (t + 0) x_min : ℝ) ∧
          (iterShortcut (t + 0) x_min : ℝ) ≤ B₂ * (x_min : ℝ)) := hjz ▸ hj_spec.2
      rw [add_zero] at hj2'; exact hj2' ht_band
    have hj_prev : ∀ i < j, B₁ * (x_min : ℝ) ≤ (iterShortcut (t + i) x_min : ℝ) ∧
        (iterShortcut (t + i) x_min : ℝ) ≤ B₂ * (x_min : ℝ) := fun i hi => by
      by_contra hnot; exact Nat.find_min hbad hi ⟨by omega, hnot⟩
    refine ⟨j, hj1, hj_spec.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hS), ?_⟩, ?_⟩⟩
    · rw [← iterShortcut_periodic_mod hcyc (t + j - 1), show t + j - 1 = t + (j - 1) by omega]
      exact hj_prev (j - 1) (by omega)
    · intro hnext; have hn2 := (Finset.mem_filter.mp hnext).2
      have hmod_next : ((t + j - 1) % S + 1) % S = (t + j) % S := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show t + j - 1 + 1 = t + j by omega]
      rw [hmod_next, ← iterShortcut_periodic_mod hcyc (t + j)] at hn2; exact hj_spec.2 hn2
  let phi : ℕ → ℕ × ℕ := fun t => if h : t ∈ I_near then let j := (hex_j t h).choose; ((t + j - 1) % S, j - 1) else (0, 0)
  have hmaps : Set.MapsTo phi (I_near : Set ℕ) ((E_exit ×ˢ Finset.range k₀ : Finset (ℕ × ℕ)) : Set _) := fun t ht => by
    have ht' := Finset.mem_coe.mp ht; simp only [phi, ht', ↓reduceDIte]
    rcases (hex_j t ht').choose_spec with ⟨_, _, he_mem⟩
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨he_mem, Finset.mem_range.mpr (by omega)⟩)
  have hinj : Set.InjOn phi (I_near : Set ℕ) := fun t₁ ht1 t₂ ht2 heq => by
    have ht1' := Finset.mem_coe.mp ht1; have ht2' := Finset.mem_coe.mp ht2
    simp only [phi, ht1', ht2', ↓reduceDIte] at heq
    have ht1_lt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht1').1).1
    have ht2_lt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht2').1).1
    set j₁ := (hex_j t₁ ht1').choose; set j₂ := (hex_j t₂ ht2').choose
    have hj1 := (hex_j t₁ ht1').choose_spec.1; have hj2 := (hex_j t₂ ht2').choose_spec.1
    have hj_eq : j₁ - 1 = j₂ - 1 := congrArg Prod.snd heq
    have hmod1 : (t₁ + (j₁ - 1)) % S = (t₂ + (j₁ - 1)) % S := by
      have he_mod : (t₁ + j₁ - 1) % S = (t₂ + j₂ - 1) % S := congrArg Prod.fst heq
      rwa [show t₁ + (j₁ - 1) = t₁ + j₁ - 1 by omega, show t₂ + (j₁ - 1) = t₂ + j₂ - 1 by omega]
    have hdvdS : (S : ℤ) ∣ ((t₁ : ℤ) - t₂) := by
      apply Int.dvd_of_emod_eq_zero
      have hsub := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
        (by exact_mod_cast hmod1 : (((t₁ + (j₁ - 1) : ℕ) : ℤ) % S) = (((t₂ + (j₁ - 1) : ℕ) : ℤ) % S))
      push_cast at hsub; simpa [show (t₁ : ℤ) + (j₁ - 1) - ((t₂ : ℤ) + (j₁ - 1)) = (t₁ : ℤ) - t₂ by ring] using hsub
    obtain ⟨q, hq⟩ := hdvdS
    by_cases hq0 : q = 0
    · rw [hq0, mul_zero] at hq; omega
    · have h1 : (S : ℤ) ≤ |((t₁ : ℤ) - t₂)| := by
        rw [hq, abs_mul, abs_of_pos (by exact_mod_cast hS)]
        exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hq0)
      have h2 : |((t₁ : ℤ) - t₂)| < (S : ℤ) := by rw [abs_lt]; constructor <;> omega
      linarith
  exact (Finset.card_le_card_of_injOn phi hmaps hinj).trans
    (by rw [Finset.card_product, Finset.card_range]; exact Nat.mul_le_mul_left _ (by omega))

lemma obd_log_xmin_cap {x_min X_small : ℕ} {η C_ceil : ℝ} (hC : 4 ≤ C_ceil) (hη : 0 < η)
    (hx_pos : 0 < x_min) (hlog_bd : η * (3 * (x_min : ℝ)) ≤ Real.log (C_ceil * (x_min : ℝ)) / Real.log 2)
    (hXs : (3 / (3 * η * Real.log 2) + C_ceil + 1) ^ 2 ≤ (X_small : ℝ)) :
    (x_min : ℝ) ≤ (X_small : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hxR : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast hx_pos
  have hC_pos : (0 : ℝ) < C_ceil := by linarith
  have hlogx : Real.log (C_ceil * (x_min : ℝ)) ≤ 2 * Real.sqrt (x_min : ℝ) + C_ceil := by
    rw [Real.log_mul hC_pos.ne' hxR.ne']
    have hC_log : Real.log C_ceil ≤ C_ceil := (Real.log_le_sub_one_of_pos hC_pos).trans (by linarith)
    have hsqrt : Real.log (x_min : ℝ) ≤ 2 * Real.sqrt (x_min : ℝ) := by
      have hls := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hxR)
      have h2 : Real.log (x_min : ℝ) = 2 * Real.log (Real.sqrt (x_min : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.log_rpow hxR]; ring
      linarith
    linarith
  have hcomb : 3 * η * Real.log 2 * (x_min : ℝ) ≤ 2 * Real.sqrt (x_min : ℝ) + C_ceil := by
    have hm := mul_le_mul_of_nonneg_right hlog_bd hl2.le
    rw [div_mul_cancel₀ _ hl2.ne'] at hm; linarith
  have hx_nn : 0 ≤ (x_min : ℝ) := Nat.cast_nonneg x_min
  have hsqrt_le : Real.sqrt (x_min : ℝ) ≤ 3 / (3 * η * Real.log 2) + C_ceil + 1 := by
    have h1 : 3 * η * Real.log 2 * (Real.sqrt (x_min : ℝ)) ^ 2 ≤ 2 * Real.sqrt (x_min : ℝ) + C_ceil := by
      rw [Real.sq_sqrt hx_nn]; linarith
    by_contra hgt
    have hs_gt : 3 / (3 * η * Real.log 2) + C_ceil + 1 < Real.sqrt (x_min : ℝ) := not_le.mp hgt
    have hlin : (3 * η * Real.log 2) * Real.sqrt (x_min : ℝ) > 3 := by
      have hm := mul_lt_mul_of_pos_left (by linarith : 3 / (3 * η * Real.log 2) < Real.sqrt (x_min : ℝ))
        (by positivity : 0 < 3 * η * Real.log 2)
      rwa [mul_div_cancel₀ _ (by positivity)] at hm
    have hs_C : C_ceil < Real.sqrt (x_min : ℝ) := by linarith [(by positivity : 0 ≤ 3 / (3 * η * Real.log 2))]
    nlinarith [Real.sqrt_nonneg (x_min : ℝ)]
  calc (x_min : ℝ) = (Real.sqrt (x_min : ℝ)) ^ 2 := (Real.sq_sqrt hx_nn).symm
    _ ≤ (3 / (3 * η * Real.log 2) + C_ceil + 1) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    _ ≤ (X_small : ℝ) := hXs

private lemma obd_h65_err :
    |((24 + 41 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 1056 / 100000 := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3_gt : (1093 / 1000 : ℝ) < Real.log 3 := by
    have hl := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 3))
    rw [Real.log_div (Real.exp_pos 1).ne' (by norm_num), Real.log_exp] at hl; linarith [Real.exp_one_lt_d9]
  have h2_split : (65 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 32 * (2 : ℝ) ^ 33) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  have h3_eq : (41 : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ 41) := by rw [Real.log_pow]; push_cast; ring
  have h65_pos : 0 < (65 : ℝ) * (Real.log 2 / Real.log 3) - 41 := by
    have hl := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ 41 < (2 : ℝ) ^ 32 * (2 : ℝ) ^ 33)
    have hdiv := (lt_div_iff₀ hl3).mpr (by linarith : (41 : ℝ) * Real.log 3 < 65 * Real.log 2)
    rw [mul_div_assoc] at hdiv; linarith
  have hmul : 65 * Real.log 2 - 41 * Real.log 3 < 1153 / 100000 := by
    have hr : ((2 : ℝ) ^ 32 * (2 : ℝ) ^ 33) / (3 : ℝ) ^ 41 - 1 < 1153 / 100000 := by norm_num
    have hl := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 32 * (2 : ℝ) ^ 33)
      (by positivity : (0 : ℝ) < (3 : ℝ) ^ 41))
    rw [Real.log_div (by positivity) (by positivity), ← h2_split, ← h3_eq] at hl; linarith
  have hmul1 : (65 * (Real.log 2 / Real.log 3) - 41) * Real.log 3 = 65 * Real.log 2 - 41 * Real.log 3 := by
    field_simp [hl3.ne']
  rw [show (24 + 41 : ℕ) = 65 by decide, Nat.cast_ofNat, abs_of_pos h65_pos]
  nlinarith [mul_lt_mul_of_pos_left hlog3_gt h65_pos]

private lemma obd_deep_53_35_tube_bound
    (ε_s η W_strip C_disp : ℝ) (N_buck : ℕ)
    (hεs_pos : 0 < ε_s) (hη_pos : 0 < η)
    (hW0_eq : Real.log (35 / (53 / 10 : ℝ)) / Real.log 3 + 2 * η + ε_s = W_strip)
    (hW_nn : 0 ≤ W_strip)
    (hfit : ((24 + 41 : ℕ) : ℝ) * W_strip +
      (64 : ℝ) * |((24 + 41 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < (113 + 1 : ℝ))
    (hNb : N_buck = Nat.floor ((Real.log (35 / (53 / 10 : ℝ)) / Real.log 3 + η) / ε_s) + 1)
    (hCdisp_ge : 1 ≤ C_disp)
    (hL2 : ∀ (a_base : ℝ) (K A : ℕ), 128 ≤ K → A ≤ K →
      let M := (58 * K) / 100
      let U := (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip K)).filter
        (fun u => onesTotal K (extendWord K u) = A)
      ∑ x : ZMod (2 ^ M),
        (((U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ)) ^ 2 ≤
        C_disp * ((U.card : ℝ) + (U.card : ℝ) ^ 2 / (2 : ℝ) ^ M)) :
    ∃ C_tube : ℝ, 0 < C_tube ∧
      ∀ (S x_min : ℕ), 1 ≤ S → 3 ≤ x_min → iterShortcut S x_min = x_min →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
        let k₀ := Nat.log 2 (5 * x_min) + (58 * Nat.log 2 (5 * x_min)) / 100
        let I_deep := (hoverBandSet S x_min (53 / 10) 35).filter
          (fun t => ∀ j ≤ k₀, (53 / 10 : ℝ) * (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧
            (iterShortcut (t + j) x_min : ℝ) ≤ 35 * (x_min : ℝ))
        (I_deep.card : ℝ) ≤ C_tube * (x_min : ℝ) ^ (47 / 100 : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨X_small, hXs⟩ := exists_nat_ge ((3 / (3 * (η / 2) * Real.log 2) + 5 + 1) ^ 2)
  obtain ⟨C_main, hCm_eq⟩ : ∃ x : ℝ, x = (N_buck : ℝ) ^ 2 * 13 * 4 * (2 : ℝ) ^ (193 : ℕ) *
      Real.sqrt C_disp * ((100 / Real.log 2 + 1) * (5 : ℝ) ^ (47 / 100 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨C_small, hCs_eq⟩ : ∃ x : ℝ, x = max ((2 : ℝ) ^ (200 : ℕ)) (35 * (X_small : ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨C_tube, hCt_eq⟩ : ∃ x : ℝ, x = max C_main C_small + 1 := ⟨_, rfl⟩
  have hCs_nn : 0 ≤ C_small := by
    rw [hCs_eq]
    exact le_trans (by positivity : (0 : ℝ) ≤ 35 * (X_small : ℝ) + 1) (le_max_right _ _)
  have hCt_pos : 0 < C_tube := by
    rw [hCt_eq]
    exact add_pos_of_nonneg_of_pos (le_trans hCs_nn (le_max_right _ _)) zero_lt_one
  refine ⟨C_tube, hCt_pos, fun S x_min hS hx3 hcyc hprim => ?_⟩
  let K : ℕ := Nat.log 2 (5 * x_min)
  let M : ℕ := (58 * K) / 100
  let k₀ : ℕ := K + M
  let I_deep := (hoverBandSet S x_min (53 / 10) 35).filter
    (fun t => ∀ j ≤ k₀, (53 / 10 : ℝ) * (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧
      (iterShortcut (t + j) x_min : ℝ) ≤ 35 * (x_min : ℝ))
  have hx1 : (1 : ℝ) ≤ (x_min : ℝ) := by exact_mod_cast (by omega : 1 ≤ x_min)
  have hx47 : (1 : ℝ) ≤ (x_min : ℝ) ^ (47 / 100 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hsub_S : I_deep ⊆ Finset.range S := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  by_cases hbig : 128 ≤ K ∧ (k₀ : ℝ) / (3 * (x_min : ℝ)) < η
  · have hsub_band : ∀ t ∈ I_deep, ∀ j ≤ K + M,
        (53 / 10 : ℝ) * (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧
          (iterShortcut (t + j) x_min : ℝ) ≤ 35 * (x_min : ℝ) := fun t ht => (Finset.mem_filter.mp ht).2
    have hWs' : W_strip = Real.log (35 / (53 / 10 : ℝ)) / Real.log 3 + 2 * η + ε_s := hW0_eq.symm
    have hd := obd_deep_dispersion_card_le (S := S) (x_min := x_min) (K := K) (M := M) (N_buck := N_buck)
      hS hx3 hbig.1 rfl rfl hcyc hprim hεs_pos hη_pos rfl hWs' hW_nn hfit hNb hbig.2 hCdisp_ge
      (fun a_base A hA => hL2 a_base K A hbig.1 hA) I_deep hsub_S hsub_band
    have hCm_le : C_main ≤ C_tube := (le_max_left _ _).trans (by rw [hCt_eq]; linarith)
    exact (hd.trans_eq (by rw [hCm_eq])).trans (mul_le_mul_of_nonneg_right hCm_le (by positivity))
  · have hinj_y := (obd_primitive_cycle_injOn hS hcyc hprim).mono (Finset.coe_subset.mpr hsub_S)
    have hmaps_y : Set.MapsTo (fun t => iterShortcut t x_min) (I_deep : Set ℕ)
        ((Finset.range (35 * x_min + 1) : Finset ℕ) : Set ℕ) := fun t ht => by
      have h0 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2 0 (Nat.zero_le _)
      rw [add_zero] at h0
      have hyN : iterShortcut t x_min ≤ 35 * x_min := by exact_mod_cast h0.2
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hyN))
    have hI_35 : I_deep.card ≤ 35 * x_min + 1 := by
      simpa using Finset.card_le_card_of_injOn _ hmaps_y hinj_y
    have hI_Csm : (I_deep.card : ℝ) ≤ C_small := by
      by_cases hK128 : K < 128
      · have h5x : (5 * x_min : ℕ) < 2 ^ (K + 1) := by
          dsimp [K]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) (5 * x_min)
        have h5x_128 : 5 * x_min < 2 ^ 128 :=
          h5x.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        have hI_200 : I_deep.card ≤ 2 ^ 200 := calc
          I_deep.card ≤ 35 * x_min + 1 := hI_35
          _ = 7 * (5 * x_min) + 1 := by ring
          _ ≤ 7 * 2 ^ 128 + 1 := by omega
          _ ≤ 2 ^ 3 * 2 ^ 128 := by
              have h7 : 7 * 2 ^ 128 + 1 ≤ 8 * 2 ^ 128 := by
                have hpos : 1 ≤ 2 ^ 128 := Nat.one_le_two_pow; omega
              rw [← show (8 : ℕ) = 2 ^ 3 by decide]; exact h7
          _ ≤ 2 ^ 200 := by
              rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide)
        have hR : (I_deep.card : ℝ) ≤ (2 : ℝ) ^ (200 : ℕ) := by exact_mod_cast hI_200
        rw [hCs_eq]; exact hR.trans (le_max_left _ _)
      · have hK_ge : 128 ≤ K := by omega
        have hk_ge : η * (3 * (x_min : ℝ)) ≤ (k₀ : ℝ) :=
          (le_div_iff₀ (by positivity)).mp (not_and.mp hbig hK_ge |> not_lt.mp)
        have hk0_2K : (k₀ : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (by omega : k₀ ≤ 2 * K)
        have h2k_5x : (2 : ℝ) ^ K ≤ 5 * (x_min : ℝ) := by
          dsimp [K]; exact_mod_cast Nat.pow_log_le_self 2 (by omega : 5 * x_min ≠ 0)
        have hlogK : (K : ℝ) ≤ Real.log (5 * (x_min : ℝ)) / Real.log 2 := by
          have hl := Real.log_le_log (by positivity) h2k_5x; rw [Real.log_pow] at hl
          exact (le_div_iff₀ hl2).mpr hl
        have hlog_bd : (η / 2) * (3 * (x_min : ℝ)) ≤ Real.log (5 * (x_min : ℝ)) / Real.log 2 := by
          linarith only [hk_ge, hk0_2K, hlogK]
        have hx_Xs := obd_log_xmin_cap (X_small := X_small) (by norm_num : (4 : ℝ) ≤ 5)
          (half_pos hη_pos) (by omega) hlog_bd hXs
        have h1 : (I_deep.card : ℝ) ≤ 35 * (x_min : ℝ) + 1 := by exact_mod_cast hI_35
        rw [hCs_eq]; exact (h1.trans (by linarith only [hx_Xs])).trans (le_max_right _ _)
    calc (I_deep.card : ℝ) ≤ C_small := hI_Csm
      _ ≤ C_tube := (le_max_right _ _).trans (by rw [hCt_eq]; linarith)
      _ ≤ C_tube * (x_min : ℝ) ^ (47 / 100 : ℝ) := le_mul_of_one_le_right hCt_pos.le hx47

/-- **`EffectiveABC`-Free `[5.30 x_min, 35 x_min]` Hover Expulsion at `M = ⌊0.58 K⌋` (`Track 73A`, `#501`):**
Identical to `#431`, requiring only `TubeOutputModTwoPowL2BoundAt58` (`128 ≤ K`, `M = (58 * K) / 100`). -/
theorem one_block_dispersion_expels_53_35_hover_at58_without_abc
    (hdisp : TubeOutputModTwoPowL2BoundAt58) (hmu : TwoThreeLogIrrationalityExponentTwo) :
    ∃ C_exp : ℝ, 0 < C_exp ∧
      ∀ (S x_min : ℕ), 1 ≤ S → 3 ≤ x_min → iterShortcut S x_min = x_min →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
        (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
        ((hoverBandSet S x_min (53 / 10) 35).card : ℝ) ≤
          2 * ((hoverExitSet S x_min (53 / 10) 35).card : ℝ) * ((hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) +
          C_exp * (S : ℝ) ^ (95 / 100 : ℝ) := by
  obtain ⟨C_κ, hCκ_pos, hmeas⟩ :=
    irrationality_exponent_two_implies_hasTwoLogMeasure_one_add_eps hmu (1 / 64) (by norm_num)
  have hcap := CollatzAnalytic.shortcut_cycle_kappa13_and_parametric_min_cap.1 (1 + 1 / 64) C_κ hmeas
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have herr_65 : (64 : ℝ) * |((24 + 41 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 1 := by
    nlinarith [obd_h65_err]
  let W_0 : ℝ := Real.log (35 / (53 / 10 : ℝ)) / Real.log 3
  have hW0_lt : W_0 < 43 / 25 := by
    have hlt := Real.log_lt_log (by positivity) (by norm_num : (35 / (53 / 10 : ℝ)) ^ 25 < (3 : ℝ) ^ 43)
    rw [Real.log_pow, Real.log_pow] at hlt
    exact (div_lt_div_iff₀ hl3 (by norm_num)).mpr (by push_cast at hlt; linarith)
  have hfit0 : (65 : ℝ) * W_0 + (64 : ℝ) * |((24 + 41 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114 := by
    nlinarith [hW0_lt, herr_65]
  let gap_W : ℝ := 114 - (65 * W_0 + (64 : ℝ) * |((24 + 41 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)|)
  let ε_s : ℝ := gap_W / (4 * 65)
  let η : ℝ := gap_W / (4 * 65)
  have hεs_pos : 0 < ε_s := by dsimp [ε_s, gap_W]; linarith
  have hη_pos : 0 < η := by dsimp [η, gap_W]; linarith
  let W_strip : ℝ := W_0 + 2 * η + ε_s
  have hW0_nn : 0 ≤ W_0 := div_nonneg (Real.log_nonneg (by norm_num)) hl3.le
  have hW_nn : 0 ≤ W_strip := by dsimp [W_strip]; positivity
  have hfit : ((24 + 41 : ℕ) : ℝ) * W_strip +
      (64 : ℝ) * |((24 + 41 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < (113 + 1 : ℝ) := by
    have hmul : (65 : ℝ) * (2 * η + ε_s) = (3 / 4 : ℝ) * gap_W := by dsimp [η, ε_s]; ring
    rw [show (24 + 41 : ℕ) = 65 by decide, Nat.cast_ofNat]; dsimp [W_strip, gap_W] at hmul ⊢
    linarith [mul_add (65 : ℝ) W_0 (2 * η + ε_s)]
  have hfit_disp : (65 : ℝ) * W_strip + (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114 := by
    rw [show ((24 + 41 : ℕ) : ℝ) = (65 : ℝ) by norm_num] at hfit
    linarith only [hfit]
  obtain ⟨C_disp, hCdisp_ge, hL2⟩ := hdisp W_strip hW_nn hfit_disp
  obtain ⟨C_tube, hCt_pos, hdeep_tube⟩ := obd_deep_53_35_tube_bound ε_s η W_strip C_disp
    (Nat.floor ((W_0 + η) / ε_s) + 1) hεs_pos hη_pos rfl hW_nn hfit rfl hCdisp_ge hL2
  let C_exp : ℝ := C_tube * (C_κ / 3) ^ (47 / 100 : ℝ) + 1
  refine ⟨C_exp, by dsimp [C_exp]; positivity, fun S x_min hS hx3 hcyc hprim hmin => ?_⟩
  let k₀ : ℕ := Nat.log 2 (5 * x_min) + (58 * Nat.log 2 (5 * x_min)) / 100
  let I_hov := hoverBandSet S x_min (53 / 10) 35
  let I_deep := I_hov.filter (fun t => ∀ j ≤ k₀, (53 / 10 : ℝ) * (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧
    (iterShortcut (t + j) x_min : ℝ) ≤ 35 * (x_min : ℝ))
  have hk0_le_2box : k₀ + 128 ≤ 2 * (hoverBoxScale x_min 35 + 128) := by
    have hK_le : Nat.log 2 (5 * x_min) ≤ hoverBoxScale x_min 35 := by
      dsimp [hoverBoxScale]
      have hc : 5 ≤ Nat.ceil (35 : ℝ) + 1 := by
        have h35N : 35 ≤ Nat.ceil (35 : ℝ) := by exact_mod_cast (Nat.le_ceil (35 : ℝ))
        omega
      exact Nat.le_trans (Nat.log_mono_right (Nat.mul_le_mul_right _ hc)) (by omega)
    omega
  have hI_split : (I_hov.card : ℝ) = ((I_hov \ I_deep).card : ℝ) + (I_deep.card : ℝ) := by
    exact_mod_cast (by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
        Finset.sdiff_union_of_subset (Finset.filter_subset _ _)] : I_hov.card = (I_hov \ I_deep).card + I_deep.card)
  have hnear_le : ((I_hov \ I_deep).card : ℝ) ≤
      2 * ((hoverExitSet S x_min (53 / 10) 35).card : ℝ) * ((hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) := by
    have hn := obd_near_exits_le (B₁ := 53 / 10) (B₂ := 35) (k₀ := k₀) hS hcyc
    dsimp only at hn
    have h1R : ((I_hov \ I_deep).card : ℝ) ≤ ((hoverExitSet S x_min (53 / 10) 35).card : ℝ) * ((k₀ + 128 : ℕ) : ℝ) := by
      dsimp only [I_hov, I_deep]
      exact_mod_cast hn
    have h2R : ((k₀ + 128 : ℕ) : ℝ) ≤ 2 * ((hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) := by exact_mod_cast hk0_le_2box
    exact (h1R.trans (mul_le_mul_of_nonneg_left h2R (Nat.cast_nonneg _))).trans_eq (by ring)
  have hdeep_le : (I_deep.card : ℝ) ≤ C_tube * (x_min : ℝ) ^ (47 / 100 : ℝ) :=
    hdeep_tube S x_min hS hx3 hcyc hprim
  have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hcap_S : (x_min : ℝ) ≤ (C_κ / 3) * (S : ℝ) ^ (2 + 1 / 64 : ℝ) := by
    rw [show (1 + 1 / 64 : ℝ) + 1 = 2 + 1 / 64 by norm_num] at hcap
    exact hcap S x_min hS (by omega) hcyc hmin
  have hrp : (x_min : ℝ) ^ (47 / 100 : ℝ) ≤ (C_κ / 3) ^ (47 / 100 : ℝ) * (S : ℝ) ^ ((2 + 1 / 64 : ℝ) * (47 / 100 : ℝ)) := by
    calc (x_min : ℝ) ^ (47 / 100 : ℝ)
        ≤ ((C_κ / 3) * (S : ℝ) ^ (2 + 1 / 64 : ℝ)) ^ (47 / 100 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hcap_S (by norm_num)
      _ = (C_κ / 3) ^ (47 / 100 : ℝ) * ((S : ℝ) ^ (2 + 1 / 64 : ℝ)) ^ (47 / 100 : ℝ) :=
          Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hS_pos _).le
      _ = (C_κ / 3) ^ (47 / 100 : ℝ) * (S : ℝ) ^ ((2 + 1 / 64 : ℝ) * (47 / 100 : ℝ)) := by
          rw [← Real.rpow_mul hS_pos.le]
  have hSr : (S : ℝ) ^ ((2 + 1 / 64 : ℝ) * (47 / 100 : ℝ)) ≤ (S : ℝ) ^ (95 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hS_ge1 (by norm_num)
  have hdeep_S : C_tube * (x_min : ℝ) ^ (47 / 100 : ℝ) ≤ C_exp * (S : ℝ) ^ (95 / 100 : ℝ) := calc
    C_tube * (x_min : ℝ) ^ (47 / 100 : ℝ)
        ≤ C_tube * ((C_κ / 3) ^ (47 / 100 : ℝ) * (S : ℝ) ^ (95 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hrp.trans (mul_le_mul_of_nonneg_left hSr (by positivity))) hCt_pos.le
    _ = (C_tube * (C_κ / 3) ^ (47 / 100 : ℝ)) * (S : ℝ) ^ (95 / 100 : ℝ) := by ring
    _ ≤ C_exp * (S : ℝ) ^ (95 / 100 : ℝ) := mul_le_mul_of_nonneg_right (by dsimp [C_exp]; linarith) (by positivity)
  linarith

/-- **`EffectiveABC`-Free `[5.30 x_min, 35 x_min]` Hover Expulsion (`Track 60C`, `#431`):**
From `TubeOutputModTwoPowL2Bound` and `TwoThreeLogIrrationalityExponentTwo` alone (zero
`EffectiveABCHypothesis`), any primitive shortcut cycle spends at most
`2 * |E| * (hoverBoxScale x_min 35 + 128) + C_exp * S^(95/100)` steps inside `[5.30 x_min, 35 x_min]`. -/
theorem one_block_dispersion_expels_53_35_hover_without_abc
    (hdisp : TubeOutputModTwoPowL2Bound) (hmu : TwoThreeLogIrrationalityExponentTwo) :
    ∃ C_exp : ℝ, 0 < C_exp ∧
      ∀ (S x_min : ℕ), 1 ≤ S → 3 ≤ x_min → iterShortcut S x_min = x_min →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
        (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
        ((hoverBandSet S x_min (53 / 10) 35).card : ℝ) ≤
          2 * ((hoverExitSet S x_min (53 / 10) 35).card : ℝ) * ((hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) +
          C_exp * (S : ℝ) ^ (95 / 100 : ℝ) :=
  one_block_dispersion_expels_53_35_hover_at58_without_abc
    (tubeOutputModTwoPowL2Bound_implies_at58 hdisp) hmu

/-! ## 2. Global `19/12` `W=64, r=32` Tube Certificate & Exit-Free `[1, 35]` `EffectiveABC` Surplus (`#431`) -/

/-- Certified `19/12` global `[1, 35]` (`W = 64`, `r = 32`) tube count `185738832 < 2^28`. -/
theorem tube_19_12_w64_r32_cert :
    (iterTubeTree 64 7 12 32 (initTubeTree 64)).foldMax = 185738832 ∧
    185738832 < 2 ^ 28 :=
  ⟨by decide, by decide⟩

/-- Certified `19/12` `[1, 35]` strip parameters fitting `W = 64 < 128` (`up = 7, dn = 12, r = 32`). -/
lemma tube_19_12_strip_params :
    ∃ (ε_s η W_strip : ℝ) (N_buck : ℕ),
      0 < ε_s ∧ 0 < η ∧
      Real.log 35 / Real.log 3 + 2 * η + ε_s = W_strip ∧
      0 ≤ W_strip ∧
      ((7 + 12 : ℕ) : ℝ) * W_strip +
        (32 : ℝ) * |((7 + 12 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (12 : ℝ)| < (64 + 1 : ℝ) ∧
      N_buck = Nat.floor ((Real.log 35 / Real.log 3 + η) / ε_s) + 1 := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog35 : Real.log 35 / Real.log 3 < 13 / 4 := by
    have h1 := Real.log_lt_log (by positivity) (by norm_num : (35 : ℝ) ^ 4 < (3 : ℝ) ^ 13)
    rw [Real.log_pow, Real.log_pow] at h1
    exact (div_lt_iff₀ hl3).mpr (by push_cast at h1; linarith)
  have herr19 : (32 : ℝ) * |(19 : ℝ) * (Real.log 2 / Real.log 3) - 12| < 2 := by
    have hl1 := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ 19 < (3 : ℝ) ^ 12)
    rw [Real.log_pow, Real.log_pow] at hl1; push_cast at hl1
    have hdiff_neg : (19 : ℝ) * (Real.log 2 / Real.log 3) - 12 < 0 := by
      rw [sub_lt_zero, ← mul_div_assoc, div_lt_iff₀ hl3]; linarith
    have hdiff_lo : -(1 / 70 : ℝ) < (19 : ℝ) * (Real.log 2 / Real.log 3) - 12 := by
      have hlog3_gt : (1 : ℝ) < Real.log 3 := by
        simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num))
      have hsub := Real.log_le_sub_one_of_pos
        (div_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ 12) (by positivity : (0 : ℝ) < (2 : ℝ) ^ 19))
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hsub
      have hr : ((3 : ℝ) ^ 12 / (2 : ℝ) ^ 19) - 1 < 1 / 70 := by norm_num
      have hnum : 12 * Real.log 3 - 19 * Real.log 2 < 1 / 70 := by push_cast at hsub; linarith
      have hid : 12 - (19 : ℝ) * (Real.log 2 / Real.log 3) =
          (12 * Real.log 3 - 19 * Real.log 2) / Real.log 3 := by field_simp [hl3.ne']
      have hdiv : (12 * Real.log 3 - 19 * Real.log 2) / Real.log 3 < 1 / 70 := by
        rw [div_lt_iff₀ hl3]; nlinarith [mul_lt_mul_of_pos_right hlog3_gt (by norm_num : (0 : ℝ) < 1 / 70)]
      linarith
    rw [abs_of_neg hdiff_neg]; linarith
  let W_0 : ℝ := Real.log 35 / Real.log 3
  let gap_W : ℝ := (65 : ℝ) - (19 * W_0 + (32 : ℝ) * |(19 : ℝ) * (Real.log 2 / Real.log 3) - 12|)
  have hgap_pos : 0 < gap_W := by dsimp [gap_W, W_0]; nlinarith [hlog35, herr19]
  let ε_s : ℝ := gap_W / (4 * 19)
  let η : ℝ := gap_W / (4 * 19)
  have hεs_pos : 0 < ε_s := by dsimp [ε_s]; positivity
  have hη_pos : 0 < η := by dsimp [η]; positivity
  let W_strip : ℝ := W_0 + 2 * η + ε_s
  have hW_nn : 0 ≤ W_strip := by dsimp [W_strip, W_0]; positivity
  have hfit : ((7 + 12 : ℕ) : ℝ) * W_strip +
      (32 : ℝ) * |((7 + 12 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (12 : ℝ)| < (64 + 1 : ℝ) := by
    have hmul : (19 : ℝ) * (2 * η + ε_s) = (3 / 4 : ℝ) * gap_W := by dsimp [η, ε_s]; ring
    rw [show (7 + 12 : ℕ) = 19 by decide, Nat.cast_ofNat]; dsimp [W_strip, gap_W] at hmul ⊢
    linarith [mul_add (19 : ℝ) W_0 (2 * η + ε_s)]
  exact ⟨ε_s, η, W_strip, Nat.floor ((W_0 + η) / ε_s) + 1, hεs_pos, hη_pos, rfl, hW_nn, hfit, rfl⟩

/-- Unconditional `19/12` `W = 64` deep-subset `[1, 35]` cardinality bound `|I_sub| ≤ C_glob * x_min^(7/8)`
for any subset `I_sub ⊆ Finset.range S` staying inside `[x_min, 35 * x_min]` across `hoverBoxScale x_min 35` steps. -/
lemma tube_19_12_deep_subset_card_le_seven_eighths :
    ∃ C_glob : ℝ, 0 < C_glob ∧
      ∀ (S x_min : ℕ), 1 ≤ S → 3 ≤ x_min → iterShortcut S x_min = x_min →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
        ∀ (I_sub : Finset ℕ), I_sub ⊆ Finset.range S →
          (∀ t ∈ I_sub, ∀ j ≤ hoverBoxScale x_min 35,
            (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧
            (iterShortcut (t + j) x_min : ℝ) ≤ 35 * (x_min : ℝ)) →
          (I_sub.card : ℝ) ≤ C_glob * (x_min : ℝ) ^ (7 / 8 : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨ε_s, η, W_strip, N_buck, hεs_pos, hη_pos, hWs_eq, hW_nn, hfit, hNb_eq⟩ := tube_19_12_strip_params
  let W_0 : ℝ := Real.log 35 / Real.log 3
  obtain ⟨X_small, hXs⟩ := exists_nat_ge ((3 / (3 * η * Real.log 2) + 144 + 1) ^ 2)
  let F : ℕ := 185738832
  have hF_cert : (iterTubeTree 64 7 12 32 (initTubeTree 64)).foldMax ≤ F := le_of_eq tube_19_12_w64_r32_cert.1
  let C_main : ℝ := (N_buck : ℝ) * (2 : ℝ) ^ (32 : ℕ) * F * (144 : ℝ) ^ (7 / 8 : ℝ)
  let C_small : ℝ := 144 * (X_small : ℝ)
  let C_glob : ℝ := max C_main C_small + 1
  have hCg_pos : 0 < C_glob := by dsimp [C_glob, C_main, C_small]; positivity
  refine ⟨C_glob, hCg_pos, fun S x_min hS hx3 hcyc hprim I_sub hsub_S hstay => ?_⟩
  let k_B := hoverBoxScale x_min 35
  have hk_le_144 : 2 ^ k_B ≤ 144 * x_min := by
    have hlog := Nat.pow_log_le_self 2 (Nat.mul_ne_zero (Nat.succ_ne_zero (Nat.ceil (35 : ℝ))) (by omega : x_min ≠ 0))
    have h35N : Nat.ceil (35 : ℝ) ≤ 35 := Nat.ceil_le.mpr (by norm_num)
    have hk_pow : 2 ^ k_B = 4 * 2 ^ Nat.log 2 ((Nat.ceil (35 : ℝ) + 1) * x_min) := by
      dsimp [k_B, hoverBoxScale]; rw [pow_add]; norm_num; ring
    calc 2 ^ k_B ≤ 4 * ((Nat.ceil (35 : ℝ) + 1) * x_min) := by rw [hk_pow]; exact Nat.mul_le_mul_left 4 hlog
      _ ≤ 4 * ((35 + 1) * x_min) := by
          exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right x_min (Nat.add_le_add_right h35N 1))
      _ = 144 * x_min := by ring
  have hx_ge1 : (1 : ℝ) ≤ (x_min : ℝ) := by exact_mod_cast (by omega : 1 ≤ x_min)
  have hx_78 : (1 : ℝ) ≤ (x_min : ℝ) ^ (7 / 8 : ℝ) := Real.one_le_rpow hx_ge1 (by norm_num)
  have hinj_word := hover_band_local_box_word_inj (S := S) (x_min := x_min) (B₁ := 1) (B₂ := 35)
    hS (by omega) le_rfl (by norm_num) hcyc hprim
  have hsub_band : I_sub ⊆ hoverBandSet S x_min 1 35 := fun t ht => by
    have h0 := hstay t ht 0 (Nat.zero_le _)
    rw [add_zero] at h0
    exact Finset.mem_filter.mpr ⟨hsub_S ht, by simpa using h0⟩
  have hS_word_inj : Set.InjOn (fun t => parityVec k_B (iterShortcut t x_min)) (I_sub : Set ℕ) :=
    hinj_word.mono (Finset.coe_subset.mpr hsub_band)
  by_cases hk_gap : (k_B : ℝ) / (3 * (x_min : ℝ)) < η
  · let Img := I_sub.image (fun t => parityVec k_B (iterShortcut t x_min))
    let toFun : List Bool → Fin k_B → Bool := fun l i => l.getD i.1 false
    let U : Finset (Fin k_B → Bool) := (Finset.range N_buck).biUnion fun j =>
      Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) (-((j : ℝ) + 1) * ε_s) W_strip k_B)
    have hinj_toFun : Set.InjOn toFun (Img : Set (List Bool)) := fun l₁ hl1 l₂ hl2 heq => by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hl1) with ⟨t₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hl2) with ⟨t₂, _, rfl⟩
      refine List.ext_getElem (by simp [parityVec_length]) fun i hi1 hi2 => ?_
      have hi : i < k_B := by simpa [parityVec_length] using hi1
      simpa [toFun, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] using congrFun heq ⟨i, hi⟩
    have hmaps_U : Set.MapsTo toFun (Img : Set (List Bool)) (U : Set (Fin k_B → Bool)) := fun l hl => by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hl) with ⟨t, ht_mem, rfl⟩
      have horb : ∀ j ≤ k_B, (1 : ℝ) * (x_min : ℝ) ≤ (iterShortcut j (iterShortcut t x_min) : ℝ) ∧
          (iterShortcut j (iterShortcut t x_min) : ℝ) ≤ 35 * (x_min : ℝ) := fun j hj => by
        rw [← iterShortcut_add]; simpa using hstay t ht_mem j hj
      have hstrip := obd_inFixedStrip_of_band hx3 le_rfl (by norm_num) hη_pos (iterShortcut t x_min) horb hk_gap
      rw [Finset.mem_coe, Finset.mem_biUnion]
      set a_y := -Real.log (((iterShortcut t x_min : ℝ)) / ((1 : ℝ) * (x_min : ℝ))) / Real.log 3
      set j := Nat.floor (-(a_y - η) / ε_s)
      have hj_lt : j < N_buck := by
        have hfl := Nat.floor_mono (div_le_div_of_nonneg_right
          (by dsimp [W_0]; linarith [hstrip.1] : -(a_y - η) ≤ W_0 + η) hεs_pos.le)
        dsimp only [W_0] at hfl
        rw [hNb_eq]; omega
      refine ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s hs => ?_⟩⟩
      have hlo : (j : ℝ) * ε_s ≤ -(a_y - η) :=
        (le_div_iff₀ hεs_pos).mp (Nat.floor_le (div_nonneg (by linarith [hstrip.2.1]) hεs_pos.le))
      have hhi : -(a_y - η) < ((j : ℝ) + 1) * ε_s := (div_lt_iff₀ hεs_pos).mp (Nat.lt_floor_add_one _)
      have hsub := hstrip.2.2 s hs
      have h1' : -(↑j + 1) * ε_s < a_y - η := by rw [neg_mul]; linarith
      have h2' : a_y - η ≤ -(↑j + 1) * ε_s + ε_s := by
        rw [show -(↑j + 1 : ℝ) * ε_s + ε_s = -(↑j * ε_s) by ring]; linarith
      exact ⟨by linarith [hsub.1, h1'], by rw [← hWs_eq]; linarith [hsub.2, h2']⟩
    have hcard_le : I_sub.card ≤ N_buck * (2 ^ 32 * F ^ (k_B / 32)) := by
      have h1 : I_sub.card ≤ U.card := by
        calc I_sub.card = Img.card := (Finset.card_image_of_injOn hS_word_inj).symm
          _ ≤ U.card := Finset.card_le_card_of_injOn toFun hmaps_U hinj_toFun
      have hrow : ∀ j ∈ Finset.range N_buck,
          (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) (-((j : ℝ) + 1) * ε_s) W_strip k_B)).card ≤
            2 ^ 32 * F ^ (k_B / 32) := fun _ _ =>
        (fixedStrip_tube_card_bound (W := 64) (up := 7) (dn := 12) (r := 32)
          (by decide) (by decide) _ W_strip hW_nn hfit (k := k_B)).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF_cert _))
      exact h1.trans (Finset.card_biUnion_le.trans ((Finset.sum_le_sum hrow).trans (by simp)))
    have hFk_bd : (F : ℝ) ^ (k_B / 32) ≤ (F : ℝ) * (144 * (x_min : ℝ)) ^ (7 / 8 : ℝ) := by
      have h2kR : (2 : ℝ) ^ k_B ≤ 144 * (x_min : ℝ) := by exact_mod_cast hk_le_144
      have hk_log : (k_B : ℝ) ≤ Real.log (144 * (x_min : ℝ)) / Real.log 2 := by
        have hl := Real.log_le_log (by positivity) h2kR; rw [Real.log_pow] at hl; exact (le_div_iff₀ hl2).mpr hl
      have hk_div : ((k_B / 32 : ℕ) : ℝ) ≤ Real.log (144 * (x_min : ℝ)) / (32 * Real.log 2) := by
        have h1 : ((k_B / 32 : ℕ) : ℝ) ≤ (k_B : ℝ) / 32 :=
          (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast Nat.div_mul_le_self k_B 32)
        have h2 := div_le_div_of_nonneg_right hk_log (by norm_num : (0 : ℝ) ≤ 32)
        rw [div_div, mul_comm (Real.log 2) 32] at h2; exact h1.trans h2
      have hFr : (F : ℝ) ^ (1 / 32 : ℝ) ≤ (2 : ℝ) ^ (7 / 8 : ℝ) := by
        have hF28 : (F : ℝ) < (2 : ℝ) ^ (28 : ℕ) := by exact_mod_cast tube_19_12_w64_r32_cert.2
        have hp := Real.rpow_le_rpow (by positivity) hF28.le (by norm_num : (0 : ℝ) ≤ 1 / 32)
        rw [← Real.rpow_natCast (2 : ℝ) 28, ← Real.rpow_mul (by norm_num)] at hp
        exact hp.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
      have hF1 : (1 : ℝ) ≤ (F : ℝ) := by norm_num [F]
      rw [← Real.rpow_natCast (F : ℝ) (k_B / 32)]
      calc (F : ℝ) ^ ((k_B / 32 : ℕ) : ℝ)
          ≤ (F : ℝ) ^ (Real.log (144 * (x_min : ℝ)) / (32 * Real.log 2)) :=
            Real.rpow_le_rpow_of_exponent_le hF1 hk_div
        _ = ((F : ℝ) ^ (1 / 32 : ℝ)) ^ (Real.log (144 * (x_min : ℝ)) / Real.log 2) := by
            rw [← Real.rpow_mul (by positivity)]; congr 1; ring
        _ ≤ ((2 : ℝ) ^ (7 / 8 : ℝ)) ^ (Real.log (144 * (x_min : ℝ)) / Real.log 2) :=
            Real.rpow_le_rpow (by positivity) hFr
              (div_nonneg (Real.log_nonneg (by nlinarith [hx_ge1])) hl2.le)
        _ = (144 * (x_min : ℝ)) ^ (7 / 8 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num), mul_comm (7 / 8 : ℝ),
              Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by positivity)]
            congr 1; field_simp [hl2.ne']
        _ ≤ (F : ℝ) * (144 * (x_min : ℝ)) ^ (7 / 8 : ℝ) := le_mul_of_one_le_left (by positivity) hF1
    have hI_R : (I_sub.card : ℝ) ≤ (N_buck : ℝ) * (2 : ℝ) ^ (32 : ℕ) * F ^ (k_B / 32) := by
      exact_mod_cast (by simpa [mul_assoc] using hcard_le : I_sub.card ≤ N_buck * 2 ^ 32 * F ^ (k_B / 32))
    calc (I_sub.card : ℝ)
        ≤ (N_buck : ℝ) * (2 : ℝ) ^ (32 : ℕ) * ((F : ℝ) * (144 * (x_min : ℝ)) ^ (7 / 8 : ℝ)) :=
          hI_R.trans (mul_le_mul_of_nonneg_left hFk_bd (by positivity))
      _ = C_main * (x_min : ℝ) ^ (7 / 8 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]; dsimp [C_main]; ring
      _ ≤ C_glob * (x_min : ℝ) ^ (7 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (by dsimp [C_glob]; linarith)) (by positivity)
  · have hI_le_2k : I_sub.card ≤ 2 ^ k_B := by
      have hm : Set.MapsTo (fun t => (fun i : Fin k_B => (parityVec k_B (iterShortcut t x_min)).getD i.1 false))
          (I_sub : Set ℕ) ((Finset.univ : Finset (Fin k_B → Bool)) : Set _) := fun _ _ => Finset.mem_univ _
      have hi : Set.InjOn (fun t => (fun i : Fin k_B => (parityVec k_B (iterShortcut t x_min)).getD i.1 false))
          (I_sub : Set ℕ) := fun t₁ ht1 t₂ ht2 heq => by
        refine hS_word_inj ht1 ht2 (List.ext_getElem (by simp [parityVec_length]) fun i hi1 hi2 => ?_)
        have hi' : i < k_B := by simpa [parityVec_length] using hi1
        simpa [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] using congrFun heq ⟨i, hi'⟩
      simpa using Finset.card_le_card_of_injOn _ hm hi
    have hlog_bd : η * (3 * (x_min : ℝ)) ≤ Real.log (144 * (x_min : ℝ)) / Real.log 2 := by
      have hk_ge : η * (3 * (x_min : ℝ)) ≤ (k_B : ℝ) := (le_div_iff₀ (by positivity)).mp (not_lt.mp hk_gap)
      have hl := Real.log_le_log (by positivity) (by exact_mod_cast hk_le_144 : (2 : ℝ) ^ k_B ≤ 144 * (x_min : ℝ))
      rw [Real.log_pow] at hl; exact hk_ge.trans ((le_div_iff₀ hl2).mpr hl)
    have hx_le_Xs := obd_log_xmin_cap (X_small := X_small) (by norm_num : (4 : ℝ) ≤ 144)
      hη_pos (by omega) hlog_bd hXs
    calc (I_sub.card : ℝ) ≤ (2 : ℝ) ^ k_B := by exact_mod_cast hI_le_2k
      _ ≤ 144 * (x_min : ℝ) := by exact_mod_cast hk_le_144
      _ ≤ C_small := by dsimp [C_small]; linarith
      _ ≤ C_glob := (le_max_right _ _).trans (by dsimp [C_glob]; linarith)
      _ ≤ C_glob * (x_min : ℝ) ^ (7 / 8 : ℝ) := le_mul_of_one_le_right hCg_pos.le hx_78

/-- **Global Exit-Free `[x_min, 35 x_min]` `W=64` Tube Bound & `EffectiveABC` Radical Surplus (`Track 60C`, `#431`):** -/
theorem global_exit_free_1_35_tube_and_abc_radical_surplus
    (habc : EffectiveABCHypothesis) :
    (∃ C_glob : ℝ, 0 < C_glob ∧
      ∀ (S x_min : ℕ), 1 ≤ S → 3 ≤ x_min → iterShortcut S x_min = x_min →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
        (∀ t : ℕ, (x_min : ℝ) ≤ (iterShortcut t x_min : ℝ) ∧ (iterShortcut t x_min : ℝ) ≤ 35 * (x_min : ℝ)) →
        (S : ℝ) ≤ C_glob * (x_min : ℝ) ^ (7 / 8 : ℝ)) ∧
    (∃ c_ε : ℝ, 0 < c_ε ∧ ∀ P m : ℕ, 1 ≤ P → 1 ≤ m →
      c_ε * ((2 : ℝ) ^ P) ^ (16 / 17 : ℝ) ≤ (radNat (absTwoThreeDiff P m) : ℝ)) := by
  obtain ⟨C_glob, hCg_pos, hsub⟩ := tube_19_12_deep_subset_card_le_seven_eighths
  obtain ⟨c_ε, hc_pos, habc_bd⟩ :=
    effective_abc_composite_radical_pow_two_lower_bound habc (ε := 1 / 16) (by norm_num)
  refine ⟨⟨C_glob, hCg_pos, fun S x_min hS hx3 hcyc hprim hband => ?_⟩,
    ⟨c_ε, hc_pos, fun P m hP hm => by
      have hbd := habc_bd P m hP hm
      rwa [show (1 : ℝ) / (1 + 1 / 16) = 16 / 17 by norm_num] at hbd⟩⟩
  simpa only [Finset.card_range] using
    hsub S x_min hS hx3 hcyc hprim (Finset.range S) (Finset.Subset.refl _) (fun t _ j _ => hband (t + j))

/-- **Principal Declaration `#431` (`Track 60C`: `EffectiveABC`-Free `[5.30, 35]` Hover Expulsion & Global `19/12` `W=64` Radical Surplus):** -/
theorem one_block_dispersion_hover_expulsion_and_global_35_radical_surplus :
    (TubeOutputModTwoPowL2Bound → TwoThreeLogIrrationalityExponentTwo →
      ∃ C_exp : ℝ, 0 < C_exp ∧
        ∀ (S x_min : ℕ), 1 ≤ S → 3 ≤ x_min → iterShortcut S x_min = x_min →
          (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
          (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
          ((hoverBandSet S x_min (53 / 10) 35).card : ℝ) ≤
            2 * ((hoverExitSet S x_min (53 / 10) 35).card : ℝ) * ((hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) +
            C_exp * (S : ℝ) ^ (95 / 100 : ℝ)) ∧
    ((iterTubeTree 64 7 12 32 (initTubeTree 64)).foldMax = 185738832 ∧ 185738832 < 2 ^ 28) ∧
    (EffectiveABCHypothesis →
      (∃ C_glob : ℝ, 0 < C_glob ∧
        ∀ (S x_min : ℕ), 1 ≤ S → 3 ≤ x_min → iterShortcut S x_min = x_min →
          (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
          (∀ t : ℕ, (x_min : ℝ) ≤ (iterShortcut t x_min : ℝ) ∧ (iterShortcut t x_min : ℝ) ≤ 35 * (x_min : ℝ)) →
          (S : ℝ) ≤ C_glob * (x_min : ℝ) ^ (7 / 8 : ℝ)) ∧
      (∃ c_ε : ℝ, 0 < c_ε ∧ ∀ P m : ℕ, 1 ≤ P → 1 ≤ m →
        c_ε * ((2 : ℝ) ^ P) ^ (16 / 17 : ℝ) ≤ (radNat (absTwoThreeDiff P m) : ℝ))) :=
  ⟨one_block_dispersion_expels_53_35_hover_without_abc,
   tube_19_12_w64_r32_cert,
   global_exit_free_1_35_tube_and_abc_radical_surplus⟩

end CollatzAnalytic.OneBlockDispersionHoverExpulsionAndGlobal35TubeCore

-- APAF Bioinformatics | OneBlockDispersionHoverExpulsionAndGlobal35TubeCore.lean | Approved | 2026-12-16
