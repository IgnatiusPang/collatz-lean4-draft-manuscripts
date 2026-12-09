/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.CycleWordFoundations
import CollatzAnalytic.TwoSwapCutRotation
import CollatzAnalytic.TwoLogPadeBeukersSharp
import CollatzAnalytic.BidirectionalEntropyHeight
import CollatzAnalytic.LinearDefectPolyBoxExclusion
import CollatzAnalytic.Tier3CNoSkippingValleyLadder
import CollatzAnalytic.SharpEntropyValleyAndCarryModes
import CollatzAnalytic.TwoBucketPairCarryForcing

/-!
# Sub-Exponential `O(K^(-1/2))` Strict-Valley Sparsity & All-Prefix Ballot Lock

Formalises the Campaign 18C analytic sparsity sharpenings for Tier 3C:

1. **`full_prefix_and_multileg_strict_valley_ballot_lock`:**
   For every strict forever-valley seed `y₀ ∈ [2^K, 2^(K+1))` (`K ≥ K₀`), Beukers–Rhin `κ = 13`
   forces `2^t < 3^(onesTotal t w)` simultaneously across all horizons `1 ≤ t ≤ K^2`.
2. **`dyadic_shell_strict_valley_subexp_sqrt_bound`:**
   Uses an elementary (zero-Stirling) tilted binomial mode-plateau bound on `[2^K, 2^(K+1))`
   to improve `dyadic_shell_strict_valley_exact_binEntropy_bound` by an explicit `24 / sqrt K`
   factor: `# {y ∈ [2^K, 2^(K+1)) : IsStrictForeverValley y} ≤ (24 / sqrt K) * 2^(H₂(log₃ 2) * K)`.
3. **`global_strict_valley_sqrt_log_power_saving`:**
   Summing over dyadic shells yields the global `[1, X]` bound
   `C₁ * X^(H₂(log₃ 2)) / sqrt(Nat.log 2 X)` for all `X ≥ 2`, accompanied by the explicit
   `> 2^27` savings witness `K_wit = 625` (`24 / sqrt 625 = 24 / 25 < 1`).
-/

namespace CollatzAnalytic.SubExponentialSqrtValleySparsity

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.LinearDefectPolyBoxExclusion
open CollatzAnalytic.Tier3CNoSkippingValleyLadder
open CollatzAnalytic.SharpEntropyValleyAndCarryModes
open CollatzAnalytic.TwoBucketPairCarryForcing

/-! ## 1. All-Prefix & Multi-Leg Ballot Lock (`1 ≤ t ≤ K^2`) -/

private lemma valley_growth_floor_bound (B t y₀ : ℕ) (hB : 1 ≤ B)
    (hdrop : ∀ s ≤ t, B ≤ iterShortcut s y₀) :
    let w : ℕ → Bool := fun k => iterShortcut k y₀ % 2 == 1
    (2 : ℝ) ^ t * (iterShortcut t y₀ : ℝ) ≤
      (3 : ℝ) ^ (onesTotal t w) * (y₀ : ℝ) *
        (1 + 1 / (3 * (B : ℝ))) ^ (onesTotal t w) := by
  have _ := hB
  intro w
  induction t with
  | zero => simp [iterShortcut, onesTotal]
  | succ s ih =>
      have ih_s := ih (fun u hu => hdrop u (Nat.le_succ_of_le hu))
      have hlb : (B : ℝ) ≤ (iterShortcut s y₀ : ℝ) := by
        exact_mod_cast hdrop s (Nat.le_succ s)
      have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
      have h1_le : 1 ≤ (iterShortcut s y₀ : ℝ) / (B : ℝ) := (one_le_div hBpos).mpr hlb
      rw [iterShortcut_succ_right, onesTotal_succ]
      cases hws : w s
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        have heven : iterShortcut s y₀ % 2 = 0 := by
          have : (iterShortcut s y₀ % 2 == 1) = false := hws
          simp only [beq_eq_false_iff_ne, ne_eq] at this
          omega
        have hstep : 2 * shortcutStep (iterShortcut s y₀) = iterShortcut s y₀ := by
          unfold shortcutStep; simp only [heven, ↓reduceIte]; omega
        have hstep_r : (2 : ℝ) * (shortcutStep (iterShortcut s y₀) : ℝ) = (iterShortcut s y₀ : ℝ) := by
          exact_mod_cast hstep
        calc (2 : ℝ) ^ (s + 1) * (shortcutStep (iterShortcut s y₀) : ℝ)
            = (2 : ℝ) ^ s * ((2 : ℝ) * (shortcutStep (iterShortcut s y₀) : ℝ)) := by
                rw [pow_succ]; ring
          _ = (2 : ℝ) ^ s * (iterShortcut s y₀ : ℝ) := by rw [hstep_r]
          _ ≤ _ := ih_s
      · simp only [↓reduceIte]
        have hne : iterShortcut s y₀ % 2 ≠ 0 := by
          have : (iterShortcut s y₀ % 2 == 1) = true := hws
          simp only [beq_iff_eq] at this
          omega
        have hstep : 2 * shortcutStep (iterShortcut s y₀) = 3 * iterShortcut s y₀ + 1 := by
          unfold shortcutStep; simp only [hne, ↓reduceIte]; omega
        have hstep_r : (2 : ℝ) * (shortcutStep (iterShortcut s y₀) : ℝ) =
            3 * (iterShortcut s y₀ : ℝ) + 1 := by exact_mod_cast hstep
        have hmul_step : 3 * (iterShortcut s y₀ : ℝ) + 1 ≤
            3 * (1 + 1 / (3 * (B : ℝ))) * (iterShortcut s y₀ : ℝ) := by
          have heq_r : 3 * (1 + 1 / (3 * (B : ℝ))) * (iterShortcut s y₀ : ℝ) =
              3 * (iterShortcut s y₀ : ℝ) + (iterShortcut s y₀ : ℝ) / (B : ℝ) := by
            field_simp [hBpos.ne']
          linarith
        calc (2 : ℝ) ^ (s + 1) * (shortcutStep (iterShortcut s y₀) : ℝ)
            = (2 : ℝ) ^ s * ((2 : ℝ) * (shortcutStep (iterShortcut s y₀) : ℝ)) := by
                rw [pow_succ]; ring
          _ = (2 : ℝ) ^ s * (3 * (iterShortcut s y₀ : ℝ) + 1) := by rw [hstep_r]
          _ ≤ (2 : ℝ) ^ s * (3 * (1 + 1 / (3 * (B : ℝ))) * (iterShortcut s y₀ : ℝ)) :=
                mul_le_mul_of_nonneg_left hmul_step (by positivity)
          _ = 3 * (1 + 1 / (3 * (B : ℝ))) * ((2 : ℝ) ^ s * (iterShortcut s y₀ : ℝ)) := by ring
          _ ≤ 3 * (1 + 1 / (3 * (B : ℝ))) *
                ((3 : ℝ) ^ onesTotal s w * (y₀ : ℝ) *
                  (1 + 1 / (3 * (B : ℝ))) ^ onesTotal s w) :=
                mul_le_mul_of_nonneg_left ih_s (by positivity)
          _ = (3 : ℝ) ^ (onesTotal s w + 1) * (y₀ : ℝ) *
                (1 + 1 / (3 * (B : ℝ))) ^ (onesTotal s w + 1) := by
                rw [pow_succ, pow_succ]; ring

theorem full_prefix_and_multileg_strict_valley_ballot_lock :
    ∃ K₀ : ℕ, 3 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      ∀ y₀ : ℕ, 2 ^ K ≤ y₀ → y₀ < 2 ^ (K + 1) → IsStrictForeverValley y₀ →
        ∀ t : ℕ, 1 ≤ t → t ≤ K ^ 2 →
          2 ^ t < 3 ^ onesTotal t (fun k => iterShortcut k y₀ % 2 == 1) := by
  rcases linear_form_two_log_kappa13_unconditional with ⟨C₁₃, hC₁₃⟩
  have hC13_pos : 0 < C₁₃ := hC₁₃.2.1
  have h13_meas := hC₁₃.2.2
  have htend : Filter.Tendsto (fun K : ℕ => (K : ℝ) ^ 28 / (2 : ℝ) ^ K) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 28 (by norm_num : (1 : ℝ) < 2)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨K₁, hK₁⟩ := htend (1 / (C₁₃ + 1)) (by positivity)
  refine ⟨max 3 K₁, le_max_left _ _, ?_⟩
  intro K hK y₀ hlo _hhi hval t ht1 htK2
  have hK3 : 3 ≤ K := le_trans (le_max_left 3 K₁) hK
  have hKK1 : K₁ ≤ K := le_trans (le_max_right 3 K₁) hK
  have hy_ge1 : 1 ≤ y₀ := le_trans (Nat.one_le_pow K 2 (by decide)) hlo
  rcases lt_or_ge t 3 with ht_lt3 | ht3
  · have hmod4 := (unbounded_orbit_tends_to_atTop_and_valley_mod4.2 y₀ hy_ge1 hval).2.1
    have h0 : iterShortcut 0 y₀ % 2 = 1 := by simp [iterShortcut]; omega
    have h1 : iterShortcut 1 y₀ = (3 * y₀ + 1) / 2 := by
      simp [iterShortcut, shortcutStep, show y₀ % 2 ≠ 0 by omega]
    have h1mod : iterShortcut 1 y₀ % 2 = 1 := by omega
    have ht_cases : t = 1 ∨ t = 2 := by omega
    rcases ht_cases with rfl | rfl
    · have ho1 : onesTotal 1 (fun k => iterShortcut k y₀ % 2 == 1) = 1 := by
        rw [onesTotal, Finset.range_one, Finset.filter_singleton]; simp [h0]
      rw [ho1]; decide
    · have ho2 : onesTotal 2 (fun k => iterShortcut k y₀ % 2 == 1) = 2 := by
        rw [onesTotal, show Finset.range 2 = {0, 1} by rfl,
          Finset.filter_insert, Finset.filter_singleton]
        simp [h0, h1mod]
      rw [ho2]; decide
  · by_contra hnot
    have hle32 : 3 ^ onesTotal t (fun k => iterShortcut k y₀ % 2 == 1) ≤ 2 ^ t := Nat.not_lt.mp hnot
    let w : ℕ → Bool := fun k => iterShortcut k y₀ % 2 == 1
    let A : ℕ := onesTotal t w
    have hA_le_t : A ≤ t := by
      unfold A onesTotal
      exact le_trans (Finset.card_filter_le (Finset.range t) (fun i => w i = true)) (by simp)
    have hnondrop : ∀ s ≤ t, 2 ^ K ≤ iterShortcut s y₀ := by
      intro s _
      cases s with
      | zero => exact hlo
      | succ m => exact le_trans hlo (Nat.le_of_lt (hval (m + 1) (by omega)))
    have hprod := valley_growth_floor_bound (2 ^ K) t y₀ (Nat.one_le_pow K 2 (by decide)) hnondrop
    push_cast at hprod
    have hy_lt : (y₀ : ℝ) < (iterShortcut t y₀ : ℝ) := by
      exact_mod_cast hval t (by omega)
    have hy_pos : (0 : ℝ) < (y₀ : ℝ) := by exact_mod_cast hy_ge1
    set u : ℝ := 1 / (3 * (2 : ℝ) ^ K)
    have hu_nonneg : 0 ≤ u := by positivity
    have h2t_lt : (2 : ℝ) ^ t < (3 : ℝ) ^ A * (1 + u) ^ A := by
      have hlt_mul : (2 : ℝ) ^ t * (y₀ : ℝ) < (2 : ℝ) ^ t * (iterShortcut t y₀ : ℝ) :=
        mul_lt_mul_of_pos_left hy_lt (by positivity)
      have hcomb := lt_of_lt_of_le hlt_mul hprod
      have hlt_rew : (2 : ℝ) ^ t * (y₀ : ℝ) < ((3 : ℝ) ^ A * (1 + u) ^ A) * (y₀ : ℝ) := by
        dsimp [u]; linarith
      exact lt_of_mul_lt_mul_right hlt_rew hy_pos.le
    have hpow_exp : (1 + u) ^ A ≤ Real.exp ((A : ℝ) * u) := by
      have h1u : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      calc (1 + u) ^ A ≤ (Real.exp u) ^ A := pow_le_pow_left₀ (by linarith) h1u A
        _ = Real.exp ((A : ℝ) * u) := (Real.exp_nat_mul u A).symm
    have h3A_pos : (0 : ℝ) < (3 : ℝ) ^ A := by positivity
    have hdiv_lt : (2 : ℝ) ^ t / (3 : ℝ) ^ A < Real.exp ((A : ℝ) * u) := by
      rw [div_lt_iff₀ h3A_pos, mul_comm (Real.exp _) ((3 : ℝ) ^ A)]
      exact lt_of_lt_of_le h2t_lt (mul_le_mul_of_nonneg_left hpow_exp h3A_pos.le)
    have hne32 : 3 ^ A ≠ 2 ^ t := by
      intro heq
      have h2 : 2 ∣ 2 ^ t := dvd_pow_self 2 (by omega)
      rw [← heq] at h2
      have hmod : (3 ^ A) % 2 = 1 := by
        induction A with
        | zero => simp
        | succ n ih => rw [pow_succ]; omega
      omega
    have hlt32_nat : 3 ^ A < 2 ^ t := lt_of_le_of_ne hle32 hne32
    have hlt32 : (3 : ℝ) ^ A < (2 : ℝ) ^ t := by exact_mod_cast hlt32_nat
    have hdiff_pos : 0 < (t : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 := by
      have hl := Real.log_lt_log h3A_pos hlt32
      rw [Real.log_pow, Real.log_pow] at hl
      linarith
    have hdiff_lt_Au : (t : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 < (A : ℝ) * u := by
      have hl := Real.log_lt_log (div_pos (by positivity) h3A_pos) hdiv_lt
      rw [Real.log_div (by positivity) h3A_pos.ne', Real.log_pow, Real.log_pow, Real.log_exp] at hl
      exact hl
    have ht_le_K2 : (t : ℝ) ≤ (K : ℝ) ^ 2 := by exact_mod_cast htK2
    have hAu_le : (A : ℝ) * u ≤ (K : ℝ) ^ 2 / (3 * (2 : ℝ) ^ K) := by
      have hAt : (A : ℝ) ≤ (t : ℝ) := by exact_mod_cast hA_le_t
      calc (A : ℝ) * u ≤ (K : ℝ) ^ 2 * u := mul_le_mul_of_nonneg_right (hAt.trans ht_le_K2) hu_nonneg
        _ = (K : ℝ) ^ 2 / (3 * (2 : ℝ) ^ K) := by dsimp [u]; ring
    have hm := h13_meas t A (by omega) hA_le_t
    rw [abs_of_pos hdiff_pos] at hm
    have ht13_le : (t : ℝ) ^ 13 ≤ (K : ℝ) ^ 26 := by
      calc (t : ℝ) ^ 13 ≤ ((K : ℝ) ^ 2) ^ 13 := pow_le_pow_left₀ (Nat.cast_nonneg _) ht_le_K2 13
        _ = (K : ℝ) ^ 26 := by ring
    have hprod_lt : (1 : ℝ) < (C₁₃ * (K : ℝ) ^ 28) / (3 * (2 : ℝ) ^ K) := by
      have hdiff_lt_K : (t : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 < (K : ℝ) ^ 2 / (3 * (2 : ℝ) ^ K) :=
        lt_of_lt_of_le hdiff_lt_Au hAu_le
      have hmul1 : ((t : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) * (C₁₃ * (t : ℝ) ^ 13) <
          ((K : ℝ) ^ 2 / (3 * (2 : ℝ) ^ K)) * (C₁₃ * (t : ℝ) ^ 13) :=
        mul_lt_mul_of_pos_right hdiff_lt_K (mul_pos hC13_pos (by positivity))
      have hmul2 : ((K : ℝ) ^ 2 / (3 * (2 : ℝ) ^ K)) * (C₁₃ * (t : ℝ) ^ 13) ≤
          ((K : ℝ) ^ 2 / (3 * (2 : ℝ) ^ K)) * (C₁₃ * (K : ℝ) ^ 26) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht13_le hC13_pos.le) (by positivity)
      have hm' : (1 : ℝ) ≤ ((t : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) * (C₁₃ * (t : ℝ) ^ 13) := by
        simpa using hm
      calc (1 : ℝ) < ((K : ℝ) ^ 2 / (3 * (2 : ℝ) ^ K)) * (C₁₃ * (t : ℝ) ^ 13) :=
            lt_of_le_of_lt hm' hmul1
        _ ≤ ((K : ℝ) ^ 2 / (3 * (2 : ℝ) ^ K)) * (C₁₃ * (K : ℝ) ^ 26) := hmul2
        _ = (C₁₃ * (K : ℝ) ^ 28) / (3 * (2 : ℝ) ^ K) := by ring
    have hsmall := hK₁ K hKK1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
    have hcontr : (C₁₃ * (K : ℝ) ^ 28) / (3 * (2 : ℝ) ^ K) < 1 := by
      have h1 : C₁₃ * ((K : ℝ) ^ 28 / (2 : ℝ) ^ K) < C₁₃ * (1 / (C₁₃ + 1)) :=
        mul_lt_mul_of_pos_left hsmall hC13_pos
      have h2 : C₁₃ * (1 / (C₁₃ + 1)) < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]; linarith
      have h3 : (C₁₃ * (K : ℝ) ^ 28) / (3 * (2 : ℝ) ^ K) ≤
          C₁₃ * ((K : ℝ) ^ 28 / (2 : ℝ) ^ K) := by
        rw [show C₁₃ * ((K : ℝ) ^ 28 / (2 : ℝ) ^ K) = (C₁₃ * (K : ℝ) ^ 28) / (2 : ℝ) ^ K by ring]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by linarith [show (0 : ℝ) < (2 : ℝ) ^ K by positivity])
      exact lt_of_le_of_lt h3 (lt_trans h1 h2)
    linarith

/-! ## 2. Elementary Zero-Stirling `24 / sqrt(K)` Mode-Plateau Bound -/

private lemma sum_choose_le_three_mul_last (K r : ℕ) (hK : r ≤ K) (hr : 5 * r ≤ 2 * K) :
    ∑ j ∈ Finset.range (r + 1), Nat.choose K j ≤ 3 * Nat.choose K r := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hr_le : r ≤ K := Nat.le_of_succ_le hK
      have h5r : 5 * r ≤ 2 * K := by omega
      have ih_r := ih hr_le h5r
      have hstep : 3 * Nat.choose K r ≤ 2 * Nat.choose K (r + 1) := by
        have hch := Nat.choose_succ_right_eq K r
        have h32 : 3 * (r + 1) ≤ 2 * (K - r) := by omega
        have hmul : (3 * Nat.choose K r) * (r + 1) ≤ (2 * Nat.choose K (r + 1)) * (r + 1) := by
          calc (3 * Nat.choose K r) * (r + 1) = Nat.choose K r * (3 * (r + 1)) := by ring
            _ ≤ Nat.choose K r * (2 * (K - r)) := Nat.mul_le_mul_left _ h32
            _ = 2 * (Nat.choose K r * (K - r)) := by ring
            _ = 2 * (Nat.choose K (r + 1) * (r + 1)) := by rw [hch]
            _ = (2 * Nat.choose K (r + 1)) * (r + 1) := by ring
        exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos r)
      rw [Finset.sum_range_succ]
      omega

private lemma plateau_num_step_ineq (K r d m : ℕ) (hK : 16 ≤ K)
    (hr_lo : K ≤ 4 * r) (hr_hi : 5 * r ≤ 2 * K) (hdm : d + 1 ≤ m) :
    ((K : ℝ) - 8 * (m : ℝ)) * (((r : ℝ) + (d : ℝ) + 1) * ((K : ℝ) - (r : ℝ))) ≤
      ((K : ℝ) - (r : ℝ) - (d : ℝ)) * (r : ℝ) * (K : ℝ) := by
  have _ := hK
  have hKr : (K : ℝ) ≤ 4 * (r : ℝ) := by exact_mod_cast hr_lo
  have h5rK : 5 * (r : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hr_hi
  have hdm_r : (d : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hdm
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
  have hlow1 : (1 / 4 : ℝ) * (K : ℝ) ≤ (r : ℝ) + (d : ℝ) + 1 := by linarith
  have hlow2 : (3 / 5 : ℝ) * (K : ℝ) ≤ (K : ℝ) - (r : ℝ) := by linarith
  have hprod_low : (3 / 20 : ℝ) * (K : ℝ) ^ 2 ≤ ((r : ℝ) + (d : ℝ) + 1) * ((K : ℝ) - (r : ℝ)) := by
    calc (3 / 20 : ℝ) * (K : ℝ) ^ 2 = ((1 / 4 : ℝ) * (K : ℝ)) * ((3 / 5 : ℝ) * (K : ℝ)) := by ring
      _ ≤ ((r : ℝ) + (d : ℝ) + 1) * ((K : ℝ) - (r : ℝ)) := mul_le_mul hlow1 hlow2 (by positivity) (by positivity)
  have h8m : (m : ℝ) * (K : ℝ) ^ 2 ≤ 8 * (m : ℝ) * (((r : ℝ) + (d : ℝ) + 1) * ((K : ℝ) - (r : ℝ))) := by
    calc (m : ℝ) * (K : ℝ) ^ 2 ≤ (6 / 5 : ℝ) * (m : ℝ) * (K : ℝ) ^ 2 := by
          have : (0 : ℝ) ≤ (m : ℝ) * (K : ℝ) ^ 2 := by positivity
          linarith
      _ = 8 * (m : ℝ) * ((3 / 20 : ℝ) * (K : ℝ) ^ 2) := by ring
      _ ≤ 8 * (m : ℝ) * (((r : ℝ) + (d : ℝ) + 1) * ((K : ℝ) - (r : ℝ))) := mul_le_mul_of_nonneg_left hprod_low (by positivity)
  have hup : (((d : ℝ) + 1) * (K : ℝ) - (r : ℝ)) * (K : ℝ) ≤ (m : ℝ) * (K : ℝ) ^ 2 := by
    calc (((d : ℝ) + 1) * (K : ℝ) - (r : ℝ)) * (K : ℝ) ≤ ((d : ℝ) + 1) * (K : ℝ) * (K : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hK_nn
      _ ≤ (m : ℝ) * (K : ℝ) * (K : ℝ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdm_r hK_nn) hK_nn
      _ = (m : ℝ) * (K : ℝ) ^ 2 := by ring
  have hid : ((K : ℝ) - 8 * (m : ℝ)) * (((r : ℝ) + (d : ℝ) + 1) * ((K : ℝ) - (r : ℝ))) -
      ((K : ℝ) - (r : ℝ) - (d : ℝ)) * (r : ℝ) * (K : ℝ) =
      (((d : ℝ) + 1) * (K : ℝ) - (r : ℝ)) * (K : ℝ) -
        8 * (m : ℝ) * (((r : ℝ) + (d : ℝ) + 1) * ((K : ℝ) - (r : ℝ))) := by ring
  linarith

private lemma tilted_binomial_plateau_bound (K r : ℕ) (hK : 16 ≤ K)
    (hr_lo : K ≤ 4 * r) (hr_hi : 5 * r ≤ 2 * K) :
    (Nat.choose K r : ℝ) ≤
      (8 / Real.sqrt (K : ℝ)) * (2 : ℝ) ^ ((K : ℝ) * binEntropy ((r : ℝ) / (K : ℝ))) := by
  have hKpos : 0 < K := by omega
  have hr_pos : 0 < r := by omega
  have hr_lt_K : r < K := by omega
  set q : ℝ := (r : ℝ) / (K : ℝ)
  have hKr_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
  have hq_pos : 0 < q := div_pos (by exact_mod_cast hr_pos) hKr_pos
  have hq_lt1 : q < 1 := (div_lt_one hKr_pos).mpr (by exact_mod_cast hr_lt_K)
  have h1mq_pos : 0 < 1 - q := by linarith
  let P : ℕ → ℝ := fun j => (Nat.choose K j : ℝ) * q ^ j * (1 - q) ^ (K - j)
  have hP_nonneg : ∀ j, 0 ≤ P j := fun j => by dsimp [P]; positivity
  have hsum_P : ∑ j ∈ Finset.range (K + 1), P j = 1 := by
    have hadd := add_pow q (1 - q) K
    have h1 : (q + (1 - q)) ^ K = 1 := by ring_nf
    rw [h1] at hadd
    rw [hadd]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [P]; ring
  set m : ℕ := Nat.sqrt K / 4
  have hm_sq_le : 16 * m ^ 2 ≤ K := by
    have h4m : 4 * m ≤ Nat.sqrt K := by dsimp [m]; omega
    have hsq : (Nat.sqrt K) ^ 2 ≤ K := by rw [sq]; exact Nat.sqrt_le K
    nlinarith
  have hm_ge1 : 1 ≤ m := by
    have : 4 ≤ Nat.sqrt K := Nat.le_sqrt.mpr (by omega)
    dsimp [m]; omega
  have h16m_le_K : 16 * m ≤ K := by
    have : m ≤ m ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) m
    nlinarith
  have hrm_le_K : r + m ≤ K := by omega
  have hsqrt_lt : Real.sqrt (K : ℝ) < 4 * ((m : ℝ) + 1) := by
    have hlt_sq : K < (Nat.sqrt K + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt K
    have hle_4 : Nat.sqrt K + 1 ≤ 4 * (m + 1) := by dsimp [m]; omega
    have hK_lt_r : (K : ℝ) < ((4 * (m + 1) : ℕ) : ℝ) ^ 2 := by
      have : K < (4 * (m + 1)) ^ 2 := lt_of_lt_of_le hlt_sq (Nat.pow_le_pow_left hle_4 2)
      exact_mod_cast this
    have hsr := @Real.sqrt_lt' (K : ℝ) (4 * ((m : ℝ) + 1)) (by positivity)
    rw [show (4 * ((m : ℝ) + 1)) ^ 2 = ((4 * (m + 1) : ℕ) : ℝ) ^ 2 by push_cast; ring] at hsr
    exact hsr.mpr hK_lt_r
  set u : ℝ := 8 * (m : ℝ) / (K : ℝ)
  have hu_le1 : u ≤ 1 := by
    dsimp [u]; rw [div_le_one hKr_pos]
    have : (8 * m : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 8 * m ≤ K)
    linarith
  have hratio_step : ∀ d : ℕ, d < m → (1 - u) * P (r + d) ≤ P (r + d + 1) := by
    intro d hd
    have hch_r : (Nat.choose K (r + d + 1) : ℝ) * ((r + d + 1 : ℕ) : ℝ) =
        (Nat.choose K (r + d) : ℝ) * ((K - (r + d) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq K (r + d)
    have hrd1_pos : (0 : ℝ) < ((r + d + 1 : ℕ) : ℝ) := by positivity
    have hKr_sub_pos : (0 : ℝ) < ((K - r : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < K - r)
    have h1mq_eq : 1 - q = ((K - r : ℕ) : ℝ) / (K : ℝ) := by
      have hcast : ((K - r : ℕ) : ℝ) = (K : ℝ) - (r : ℝ) := by
        exact_mod_cast Nat.cast_sub hr_lt_K.le
      dsimp [q]; rw [hcast]; field_simp [hKr_pos.ne']
    have hP_next : P (r + d + 1) =
        P (r + d) * (((K - (r + d) : ℕ) : ℝ) * (r : ℝ) /
          (((r + d + 1 : ℕ) : ℝ) * ((K - r : ℕ) : ℝ))) := by
      have hK_sub1 : K - (r + d) = (K - (r + d + 1)) + 1 := by omega
      have hch_div : (Nat.choose K (r + d + 1) : ℝ) =
          (Nat.choose K (r + d) : ℝ) * ((K - (r + d) : ℕ) : ℝ) / ((r + d + 1 : ℕ) : ℝ) :=
        (eq_div_iff hrd1_pos.ne').mpr hch_r
      have hq_over : q / (1 - q) = (r : ℝ) / ((K - r : ℕ) : ℝ) := by
        dsimp [q]; rw [h1mq_eq]; field_simp [hKr_pos.ne', hKr_sub_pos.ne']
      dsimp only [P]
      rw [hch_div, show q ^ (r + d + 1) = q ^ (r + d) * q by rw [pow_succ]]
      have hpow1mq : (1 - q) ^ (K - (r + d)) = (1 - q) ^ (K - (r + d + 1)) * (1 - q) := by
        rw [hK_sub1, pow_succ]
      rw [hpow1mq]
      have hsplit : (Nat.choose K (r + d) : ℝ) * ((K - (r + d) : ℕ) : ℝ) /
          ((r + d + 1 : ℕ) : ℝ) * (q ^ (r + d) * q) * (1 - q) ^ (K - (r + d + 1)) =
          (Nat.choose K (r + d) : ℝ) * q ^ (r + d) *
            ((1 - q) ^ (K - (r + d + 1)) * (1 - q)) *
            (((K - (r + d) : ℕ) : ℝ) * (q / (1 - q)) / ((r + d + 1 : ℕ) : ℝ)) := by
        field_simp [hrd1_pos.ne', h1mq_pos.ne']
      rw [hsplit, hq_over]; ring
    rw [hP_next]
    have hnum_ge : (1 - u) * (((r + d + 1 : ℕ) : ℝ) * ((K - r : ℕ) : ℝ)) ≤
        ((K - (r + d) : ℕ) : ℝ) * (r : ℝ) := by
      have hineq := plateau_num_step_ineq K r d m hK hr_lo hr_hi (by omega)
      have hcast1 : ((K - (r + d) : ℕ) : ℝ) = (K : ℝ) - (r : ℝ) - (d : ℝ) := by
        rw [Nat.cast_sub (by omega : r + d ≤ K)]; push_cast; ring
      have hcast2 : ((K - r : ℕ) : ℝ) = (K : ℝ) - (r : ℝ) := by
        rw [Nat.cast_sub hr_lt_K.le]
      have hcast3 : ((r + d + 1 : ℕ) : ℝ) = (r : ℝ) + (d : ℝ) + 1 := by push_cast; ring
      rw [hcast1, hcast2, hcast3]
      dsimp [u]
      rw [show (1 - 8 * (m : ℝ) / (K : ℝ)) * (((r : ℝ) + (d : ℝ) + 1) * ((K : ℝ) - (r : ℝ))) =
          ((K : ℝ) - 8 * (m : ℝ)) * (((r : ℝ) + (d : ℝ) + 1) * ((K : ℝ) - (r : ℝ))) / (K : ℝ) by
            field_simp [hKr_pos.ne'], div_le_iff₀ hKr_pos]
      exact hineq
    have hfrac_ge : 1 - u ≤ ((K - (r + d) : ℕ) : ℝ) * (r : ℝ) /
        (((r + d + 1 : ℕ) : ℝ) * ((K - r : ℕ) : ℝ)) :=
      (le_div_iff₀ (mul_pos hrd1_pos hKr_sub_pos)).mpr hnum_ge
    rw [mul_comm (1 - u)]
    exact mul_le_mul_of_nonneg_left hfrac_ge (hP_nonneg (r + d))
  have hP_plateau : ∀ d : ℕ, d ≤ m → (1 / 2 : ℝ) * P r ≤ P (r + d) := by
    intro d hd
    have hpow_ge : (1 - u) ^ d * P r ≤ P (r + d) := by
      induction d with
      | zero => simp
      | succ d ihd =>
          have ih' := ihd (Nat.le_of_succ_le hd)
          have hst := hratio_step d (Nat.lt_of_succ_le hd)
          have h1 : (1 - u) ^ (d + 1) * P r = (1 - u) * ((1 - u) ^ d * P r) := by
            rw [pow_succ]; ring
          rw [h1]
          exact le_trans (mul_le_mul_of_nonneg_left ih' (by linarith)) hst
    have hdu : 1 / 2 ≤ (1 - u) ^ d := by
      have hbern : 1 - (d : ℝ) * u ≤ (1 - u) ^ d := by
        have h0u : 0 ≤ 1 - u := by linarith
        clear hpow_ge hratio_step hP_nonneg hsum_P hsqrt_lt hrm_le_K
        induction d with
        | zero => simp
        | succ k ihk =>
            have hk_le : 1 - (k : ℝ) * u ≤ (1 - u) ^ k := ihk (Nat.le_of_succ_le hd)
            have hstep : (1 - (k : ℝ) * u) * (1 - u) ≤ (1 - u) ^ (k + 1) := by
              rw [pow_succ]; exact mul_le_mul_of_nonneg_right hk_le h0u
            have hu0 : 0 ≤ u := by positivity
            have hku0 : 0 ≤ (k : ℝ) * u ^ 2 := by positivity
            push_cast; nlinarith
      have hdm : (d : ℝ) * u ≤ 1 / 2 := by
        have hm2_K : 16 * ((m : ℝ) ^ 2) ≤ (K : ℝ) := by exact_mod_cast hm_sq_le
        have hdm_r : (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast hd
        dsimp [u]
        rw [show (d : ℝ) * (8 * (m : ℝ) / (K : ℝ)) = 8 * ((d : ℝ) * (m : ℝ)) / (K : ℝ) by ring,
          div_le_iff₀ hKr_pos]
        nlinarith
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right hdu (hP_nonneg r)) hpow_ge
  have hsum_plateau : ((m + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * P r) ≤ ∑ j ∈ Finset.range (K + 1), P j := by
    have hsum1 : ((m + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * P r) ≤
        ∑ d ∈ Finset.range (m + 1), P (r + d) := by
      calc ((m + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * P r)
          = ((Finset.range (m + 1)).card : ℝ) * ((1 / 2 : ℝ) * P r) := by rw [Finset.card_range]
        _ = ∑ _d ∈ Finset.range (m + 1), ((1 / 2 : ℝ) * P r) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ d ∈ Finset.range (m + 1), P (r + d) :=
            Finset.sum_le_sum fun d hd => hP_plateau d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))
    have hsum2 : ∑ d ∈ Finset.range (m + 1), P (r + d) ≤ ∑ j ∈ Finset.range (K + 1), P j := by
      have himg : ∑ d ∈ Finset.range (m + 1), P (r + d) =
          ∑ j ∈ (Finset.range (m + 1)).image (fun d => r + d), P j := by
        rw [Finset.sum_image]; intro a _ b _ hab; dsimp only at hab; omega
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hP_nonneg j)
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨d, hd, rfl⟩
      have hd_le : d ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      exact Finset.mem_range.mpr (by omega)
    exact le_trans hsum1 hsum2
  rw [hsum_P] at hsum_plateau
  have hPr_le : P r ≤ 8 / Real.sqrt (K : ℝ) := by
    have hsqrt_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hKr_pos
    have hm1_r : (Real.sqrt (K : ℝ) / 8) * P r ≤ ((m + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * P r) := by
      have hm1_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hm1_cast]
      have : Real.sqrt (K : ℝ) / 8 ≤ ((m : ℝ) + 1) / 2 := by linarith
      calc (Real.sqrt (K : ℝ) / 8) * P r ≤ (((m : ℝ) + 1) / 2) * P r :=
            mul_le_mul_of_nonneg_right this (hP_nonneg r)
        _ = ((m : ℝ) + 1) * ((1 / 2 : ℝ) * P r) := by ring
    exact (le_div_iff₀ hsqrt_pos).mpr (by linarith [le_trans hm1_r hsum_plateau])
  have hnorm_eq : q ^ r * (1 - q) ^ (K - r) * (2 : ℝ) ^ ((K : ℝ) * binEntropy q) = 1 := by
    have hqr_eq : q ^ r = Real.exp ((r : ℝ) * Real.log q) := by
      rw [← Real.rpow_natCast q r, Real.rpow_def_of_pos hq_pos, mul_comm]
    have h1mqr_eq : (1 - q) ^ (K - r) = Real.exp (((K - r : ℕ) : ℝ) * Real.log (1 - q)) := by
      rw [← Real.rpow_natCast (1 - q) (K - r), Real.rpow_def_of_pos h1mq_pos, mul_comm]
    have h2H_eq : (2 : ℝ) ^ ((K : ℝ) * binEntropy q) =
        Real.exp ((K : ℝ) * (-q * Real.log q - (1 - q) * Real.log (1 - q))) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      unfold binEntropy
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp [hlog2]
    have hKr_sub : ((K - r : ℕ) : ℝ) = (K : ℝ) - (r : ℝ) := by
      exact_mod_cast Nat.cast_sub hr_lt_K.le
    have hKq : (K : ℝ) * q = (r : ℝ) := by dsimp [q]; field_simp [hKr_pos.ne']
    have hK1mq : (K : ℝ) * (1 - q) = (K : ℝ) - (r : ℝ) := by
      dsimp [q]; field_simp [hKr_pos.ne']
    rw [hqr_eq, h1mqr_eq, h2H_eq, ← Real.exp_add, ← Real.exp_add]
    have hzero : (r : ℝ) * Real.log q + ((K - r : ℕ) : ℝ) * Real.log (1 - q) +
        (K : ℝ) * (-q * Real.log q - (1 - q) * Real.log (1 - q)) = 0 := by
      rw [hKr_sub]
      calc (r : ℝ) * Real.log q + ((K : ℝ) - (r : ℝ)) * Real.log (1 - q) +
            (K : ℝ) * (-q * Real.log q - (1 - q) * Real.log (1 - q))
          = ((r : ℝ) - (K : ℝ) * q) * Real.log q +
              (((K : ℝ) - (r : ℝ)) - (K : ℝ) * (1 - q)) * Real.log (1 - q) := by ring
        _ = 0 := by rw [hKq, hK1mq]; ring
    rw [hzero, Real.exp_zero]
  have hmul_2H := mul_le_mul_of_nonneg_right hPr_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((K : ℝ) * binEntropy q))
  have hlhs : P r * (2 : ℝ) ^ ((K : ℝ) * binEntropy q) = (Nat.choose K r : ℝ) := by
    dsimp [P]
    calc (Nat.choose K r : ℝ) * q ^ r * (1 - q) ^ (K - r) * (2 : ℝ) ^ ((K : ℝ) * binEntropy q)
        = (Nat.choose K r : ℝ) * (q ^ r * (1 - q) ^ (K - r) * (2 : ℝ) ^ ((K : ℝ) * binEntropy q)) := by ring
      _ = (Nat.choose K r : ℝ) * 1 := by rw [hnorm_eq]
      _ = (Nat.choose K r : ℝ) := mul_one _
  linarith

theorem dyadic_shell_strict_valley_subexp_sqrt_bound :
    ∃ K₀ : ℕ, 16 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      ((((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)).card : ℕ) : ℝ) ≤
        (24 / Real.sqrt (K : ℝ)) * (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ)) := by
  rcases full_prefix_and_multileg_strict_valley_ballot_lock with ⟨K₀, _, hK₀⟩
  refine ⟨max K₀ 16, le_max_right _ _, ?_⟩
  intro K hK
  have hKK₀ : K₀ ≤ K := le_trans (le_max_left _ _) hK
  have hK16 : 16 ≤ K := le_trans (le_max_right _ _) hK
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set p : ℝ := Real.log 2 / Real.log 3
  have hp_gt_35 : 3 / 5 < p := by
    have hpow : (3 : ℝ) ^ 3 < (2 : ℝ) ^ 5 := by norm_num
    have hl := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hl; norm_num at hl
    dsimp [p]; rw [lt_div_iff₀ hlog3]; linarith
  have hp_lt_1219 : p < 12 / 19 := by
    have hpow : (2 : ℝ) ^ 19 < (3 : ℝ) ^ 12 := by norm_num
    have hl := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hl; norm_num at hl
    dsimp [p]; rw [div_lt_iff₀ hlog3]; linarith
  set r : ℕ := Nat.floor ((1 - p) * (K : ℝ))
  have hr_lo : K ≤ 4 * r := by
    have hK_r : (16 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK16
    have hfl_ge : (1 - p) * (K : ℝ) - 1 < (r : ℝ) := by
      have := Nat.lt_floor_add_one ((1 - p) * (K : ℝ)); linarith
    exact_mod_cast (by nlinarith : (K : ℝ) ≤ 4 * (r : ℝ))
  have hr_hi : 5 * r ≤ 2 * K := by
    have h1mp_nn : 0 ≤ (1 - p) * (K : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have hr_le : (r : ℝ) ≤ (1 - p) * (K : ℝ) := Nat.floor_le h1mp_nn
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    exact_mod_cast (by nlinarith : (5 : ℝ) * (r : ℝ) < 2 * (K : ℝ)).le
  have hr_le_K : r ≤ K := by omega
  have hr_pos : 0 < r := by omega
  let S_shell := (Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)
  let Z : ℕ → Finset (Fin K) := fun y =>
    Finset.univ.filter (fun i : Fin K => (iterShortcut i.val y % 2 == 1) = false)
  let B_ham : Finset (Finset (Fin K)) :=
    (Finset.range (r + 1)).biUnion (fun j => (Finset.univ : Finset (Fin K)).powersetCard j)
  have hS_card : S_shell.card ≤ B_ham.card := by
    refine Finset.card_le_card_of_injOn Z ?_ ?_
    · intro y hy
      simp only [S_shell, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hy
      rcases hy with ⟨⟨hy_lo, hy_hi⟩, hy_val⟩
      let w : ℕ → Bool := fun k => iterShortcut k y % 2 == 1
      have h2_lt_3 := hK₀ K hKK₀ y hy_lo hy_hi hy_val K (by omega)
        (Nat.le_self_pow (by decide : 2 ≠ 0) K)
      have hlog_lt : (K : ℝ) * Real.log 2 < (onesTotal K w : ℝ) * Real.log 3 := by
        have hl := Real.log_lt_log (by positivity) (by exact_mod_cast h2_lt_3 : (2 : ℝ) ^ K < (3 : ℝ) ^ onesTotal K w)
        rwa [Real.log_pow, Real.log_pow] at hl
      have hpK_lt_A : p * (K : ℝ) < (onesTotal K w : ℝ) := by
        dsimp [p]; rw [div_mul_eq_mul_div, div_lt_iff₀ hlog3]; linarith
      have hZ_sum : (Z y).card + onesTotal K w = K := by
        let f_fin := Finset.univ.filter (fun i : Fin K => w i.val = true)
        have hdisj : Disjoint (Z y) f_fin := by
          rw [Finset.disjoint_left]; intro i hi1 hi2
          simp only [Z, f_fin, w, Finset.mem_filter] at hi1 hi2
          rw [hi1.2] at hi2; exact Bool.false_ne_true hi2.2
        have hunion : Z y ∪ f_fin = Finset.univ := by
          ext i; simp only [Z, f_fin, w, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases (iterShortcut i.val y % 2 == 1) <;> simp
        have hpart : (Z y).card + f_fin.card = K := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
        have hf_eq : f_fin.card = onesTotal K w := by
          unfold onesTotal
          refine Finset.card_bij (fun i _ => i.val)
            (fun i hi => by
              simp only [f_fin, Finset.mem_filter] at hi
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, hi.2⟩)
            (fun _ _ _ _ h => Fin.ext h)
            (fun k hk => by
              simp only [Finset.mem_filter, Finset.mem_range] at hk
              exact ⟨⟨k, hk.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2⟩, rfl⟩)
        omega
      have hZ_le_r : (Z y).card ≤ r := by
        have hcast : ((Z y).card : ℝ) + (onesTotal K w : ℝ) = (K : ℝ) := by exact_mod_cast hZ_sum
        exact Nat.le_floor (by linarith : ((Z y).card : ℝ) < (1 - p) * (K : ℝ)).le
      exact Finset.mem_biUnion.mpr ⟨(Z y).card, Finset.mem_range.mpr (Nat.lt_succ_of_le hZ_le_r),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
    · intro y₁ hy₁ y₂ hy₂ hZeq
      simp only [S_shell, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ico] at hy₁ hy₂
      refine bucketA_word_inj_on_shell K y₁ y₂ hy₁.1.1 hy₁.1.2 hy₂.1.1 hy₂.1.2 ?_
      intro i hiK
      let iFin : Fin K := ⟨i, hiK⟩
      have hmem : (iFin ∈ Z y₁) ↔ (iFin ∈ Z y₂) := by rw [hZeq]
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      cases h1 : (iterShortcut i y₁ % 2 == 1) <;> cases h2 : (iterShortcut i y₂ % 2 == 1)
      · rfl
      · exfalso; have := hmem.mp (h1 : (iterShortcut iFin.val y₁ % 2 == 1) = false); simp [iFin, h2] at this
      · exfalso; have := hmem.mpr (h2 : (iterShortcut iFin.val y₂ % 2 == 1) = false); simp [iFin, h1] at this
      · rfl
  have hB_card : B_ham.card = ∑ j ∈ Finset.range (r + 1), Nat.choose K j := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun j _ => by simp [Finset.card_powersetCard, Fintype.card_fin]
    · intro j₁ _ j₂ _ hne
      exact Finset.disjoint_left.mpr fun s hs₁ hs₂ =>
        hne (by rw [Finset.mem_powersetCard] at hs₁ hs₂; exact hs₁.2.symm.trans hs₂.2)
  have hS_le_q : (S_shell.card : ℝ) ≤
      (24 / Real.sqrt (K : ℝ)) * (2 : ℝ) ^ ((K : ℝ) * binEntropy ((r : ℝ) / (K : ℝ))) := by
    have h1 : (S_shell.card : ℝ) ≤ (B_ham.card : ℝ) := by exact_mod_cast hS_card
    have h2 : (B_ham.card : ℝ) ≤ 3 * (Nat.choose K r : ℝ) := by
      rw [hB_card]; exact_mod_cast sum_choose_le_three_mul_last K r hr_le_K hr_hi
    have h3 : 3 * (Nat.choose K r : ℝ) ≤
        3 * ((8 / Real.sqrt (K : ℝ)) * (2 : ℝ) ^ ((K : ℝ) * binEntropy ((r : ℝ) / (K : ℝ)))) :=
      mul_le_mul_of_nonneg_left (tilted_binomial_plateau_bound K r hK16 hr_lo hr_hi) (by norm_num)
    calc (S_shell.card : ℝ)
        ≤ 3 * ((8 / Real.sqrt (K : ℝ)) * (2 : ℝ) ^ ((K : ℝ) * binEntropy ((r : ℝ) / (K : ℝ)))) :=
          le_trans h1 (le_trans h2 h3)
      _ = (24 / Real.sqrt (K : ℝ)) * (2 : ℝ) ^ ((K : ℝ) * binEntropy ((r : ℝ) / (K : ℝ))) := by ring
  have hrK_pos : 0 < (r : ℝ) / (K : ℝ) :=
    div_pos (by exact_mod_cast hr_pos) (by exact_mod_cast (by omega : 0 < K))
  have hrK_le : (r : ℝ) / (K : ℝ) ≤ 1 - p :=
    (div_le_iff₀ (by exact_mod_cast (by omega : 0 < K))).mpr
      (Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg _)))
  have hent_symm : ∀ x : ℝ, binEntropy (1 - x) = binEntropy x := fun x => by
    unfold binEntropy; rw [show 1 - (1 - x) = x by ring]; ring
  have hent_mono : binEntropy ((r : ℝ) / (K : ℝ)) ≤ binEntropy p := by
    rw [← hent_symm ((r : ℝ) / (K : ℝ))]
    exact binEntropy_strictAntiOn.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hexp_le : (2 : ℝ) ^ ((K : ℝ) * binEntropy ((r : ℝ) / (K : ℝ))) ≤
      (2 : ℝ) ^ (binEntropy p * (K : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have := mul_le_mul_of_nonneg_left hent_mono (Nat.cast_nonneg K); linarith)
  exact le_trans hS_le_q (mul_le_mul_of_nonneg_left hexp_le (by positivity))

/-! ## 3. Global `[1, X]` `O(X^{H₂(log₃ 2)} / sqrt(log₂ X))` Power-Saving Bound -/

theorem global_strict_valley_sqrt_log_power_saving :
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ X : ℕ, 2 ≤ X →
      ((((Finset.Icc 1 X).filter (fun y => IsStrictForeverValley y)).card : ℕ) : ℝ) ≤
        C₁ * (X : ℝ) ^ binEntropy (Real.log 2 / Real.log 3) / Real.sqrt (Nat.log 2 X : ℝ)) ∧
    (∃ K_wit : ℕ, 2 ^ 27 < 2 ^ K_wit ∧ (24 / Real.sqrt (K_wit : ℝ)) < 1) := by
  have hglobal := global_strict_valley_exact_binEntropy_power_saving.1
  rcases hglobal with ⟨C₀, hC₀_pos, hC₀_bd⟩
  rcases dyadic_shell_strict_valley_subexp_sqrt_bound with ⟨K₀, hK₀16, hK₀_bd⟩
  rcases binEntropy_p0_bounds with ⟨hH_pos, _⟩
  set α : ℝ := binEntropy (Real.log 2 / Real.log 3)
  have hα_pos : 0 < α := hH_pos
  have hα_half : (1 / 2 : ℝ) < α :=
    lt_trans (by norm_num) two_bucket_low_switch_strict_subentropy_bound.1.2
  set r : ℝ := (2 : ℝ) ^ α
  have hr_gt1 : 1 < r := by
    dsimp [r]; rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hα_pos
  set K_half : ℕ := max (2 * K₀) 8
  set C₁ : ℝ := max (C₀ * Real.sqrt (K_half : ℝ)) (C₀ + 48 * (r / (r - 1)))
  have hC₁_pos : 0 < C₁ := by
    have : 0 < C₀ * Real.sqrt (K_half : ℝ) := by positivity
    exact lt_of_lt_of_le this (le_max_left _ _)
  refine ⟨⟨C₁, hC₁_pos, ?_⟩, ?_⟩
  · intro X hX2
    set L : ℕ := Nat.log 2 X
    have hL_ge1 : 1 ≤ L := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : X ≠ 0)).mpr (by omega)
    have hsqrtL_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hL_ge1)
    by_cases hL_small : L ≤ K_half
    · have h1 := hC₀_bd X (by omega)
      have hC0_le : C₀ * Real.sqrt (L : ℝ) ≤ C₁ :=
        le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hL_small)) hC₀_pos.le)
          (le_max_left _ _)
      have hfrac : C₀ * (X : ℝ) ^ α ≤ C₁ * (X : ℝ) ^ α / Real.sqrt (L : ℝ) := by
        rw [le_div_iff₀ hsqrtL_pos]
        calc C₀ * (X : ℝ) ^ α * Real.sqrt (L : ℝ) = (C₀ * Real.sqrt (L : ℝ)) * (X : ℝ) ^ α := by ring
          _ ≤ C₁ * (X : ℝ) ^ α := mul_le_mul_of_nonneg_right hC0_le (by positivity)
      exact le_trans h1 hfrac
    · have hL_gt : K_half < L := Nat.lt_of_not_ge hL_small
      set M : ℕ := L / 2
      have hM_ge_K0 : K₀ ≤ M := by dsimp [M, K_half] at hL_gt ⊢; omega
      have hM_ge4 : 4 ≤ M := by dsimp [M, K_half] at hL_gt ⊢; omega
      have hX_split : (Finset.Icc 1 X).filter (fun y => IsStrictForeverValley y) ⊆
          (Finset.Icc 1 (2 ^ M)).filter (fun y => IsStrictForeverValley y) ∪
            (Finset.Ico M (L + 1)).biUnion (fun K =>
              (Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)) := by
        intro y hy
        rw [Finset.mem_filter, Finset.mem_Icc] at hy
        rcases hy with ⟨⟨hy1, hyX⟩, hy_val⟩
        by_cases hyM : y ≤ 2 ^ M
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy1, hyM⟩, hy_val⟩)
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Nat.log 2 y, ?_, ?_⟩)
          · have hlog_lo : M ≤ Nat.log 2 y :=
              (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : y ≠ 0)).mpr (by omega)
            exact Finset.mem_Ico.mpr ⟨hlog_lo, Nat.lt_succ_of_le (Nat.log_mono_right hyX)⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
              ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide : 1 < 2) y⟩, hy_val⟩
      have hc1 := Finset.card_le_card hX_split
      have hc2 : (((Finset.Icc 1 (2 ^ M)).filter (fun y => IsStrictForeverValley y) ∪
          (Finset.Ico M (L + 1)).biUnion (fun K =>
            (Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y))).card) ≤
          ((Finset.Icc 1 (2 ^ M)).filter (fun y => IsStrictForeverValley y)).card +
            ∑ K ∈ Finset.Ico M (L + 1),
              ((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)).card :=
        le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _)
      have hcard_split : (((Finset.Icc 1 X).filter (fun y => IsStrictForeverValley y)).card : ℝ) ≤
          (((Finset.Icc 1 (2 ^ M)).filter (fun y => IsStrictForeverValley y)).card : ℝ) +
            ∑ K ∈ Finset.Ico M (L + 1),
              (((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)).card : ℝ) := by
        exact_mod_cast le_trans hc1 hc2
      have hlow_bd : (((Finset.Icc 1 (2 ^ M)).filter (fun y => IsStrictForeverValley y)).card : ℝ) ≤
          C₀ * (X : ℝ) ^ α / Real.sqrt (L : ℝ) := by
        have hc := hC₀_bd (2 ^ M) (Nat.one_le_pow M 2 (by decide))
        have hlin_pow : ∀ n : ℕ, 4 ≤ n → 2 * n + 1 ≤ 2 ^ n := by
          intro n hn; induction n with
          | zero => omega
          | succ k ih =>
              by_cases hk : k < 4
              · have : k = 3 := by omega
                subst this; decide
              · have := ih (by omega); rw [pow_succ]; omega
        have hL_le_2LM : L ≤ 2 ^ (L - M) :=
          le_trans (by dsimp [M]; omega : L ≤ 2 * (L - M) + 1)
            (hlin_pow (L - M) (by dsimp [M] at hM_ge4 ⊢; omega))
        have hsqrt_le_a : Real.sqrt (L : ℝ) ≤ ((2 ^ (L - M) : ℕ) : ℝ) ^ α := by
          have h1 : Real.sqrt (L : ℝ) ≤ ((2 ^ (L - M) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (by exact_mod_cast hL_le_2LM)
          have h2 : ((2 ^ (L - M) : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ ((2 ^ (L - M) : ℕ) : ℝ) ^ α :=
            Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast Nat.one_le_pow (L - M) 2 (by decide)) hα_half.le
          exact le_trans h1 h2
        have h2L_le_X : ((2 ^ L : ℕ) : ℝ) ≤ (X : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
        have hprod_eq : ((2 ^ (L - M) : ℕ) : ℝ) ^ α * ((2 ^ M : ℕ) : ℝ) ^ α = ((2 ^ L : ℕ) : ℝ) ^ α := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          congr 1; norm_cast; rw [← pow_add, Nat.sub_add_cancel (by dsimp [M]; omega : M ≤ L)]
        have hmain : Real.sqrt (L : ℝ) * (C₀ * ((2 ^ M : ℕ) : ℝ) ^ α) ≤ C₀ * (X : ℝ) ^ α := by
          calc Real.sqrt (L : ℝ) * (C₀ * ((2 ^ M : ℕ) : ℝ) ^ α)
              = C₀ * (Real.sqrt (L : ℝ) * ((2 ^ M : ℕ) : ℝ) ^ α) := by ring
            _ ≤ C₀ * (((2 ^ (L - M) : ℕ) : ℝ) ^ α * ((2 ^ M : ℕ) : ℝ) ^ α) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt_le_a (by positivity)) hC₀_pos.le
            _ = C₀ * ((2 ^ L : ℕ) : ℝ) ^ α := by rw [hprod_eq]
            _ ≤ C₀ * (X : ℝ) ^ α :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2L_le_X hα_pos.le) hC₀_pos.le
        rw [le_div_iff₀ hsqrtL_pos]
        calc (((Finset.Icc 1 (2 ^ M)).filter (fun y => IsStrictForeverValley y)).card : ℝ) *
              Real.sqrt (L : ℝ)
            ≤ (C₀ * ((2 ^ M : ℕ) : ℝ) ^ α) * Real.sqrt (L : ℝ) :=
              mul_le_mul_of_nonneg_right hc hsqrtL_pos.le
          _ = Real.sqrt (L : ℝ) * (C₀ * ((2 ^ M : ℕ) : ℝ) ^ α) := by ring
          _ ≤ C₀ * (X : ℝ) ^ α := hmain
      have hhigh_bd : (∑ K ∈ Finset.Ico M (L + 1),
          (((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)).card : ℝ)) ≤
          (48 * (r / (r - 1))) * (X : ℝ) ^ α / Real.sqrt (L : ℝ) := by
        have hsqrt_4K : ∀ K ∈ Finset.Ico M (L + 1),
            24 / Real.sqrt (K : ℝ) ≤ 48 / Real.sqrt (L : ℝ) := by
          intro K hKmem
          have hMK : M ≤ K := (Finset.mem_Ico.mp hKmem).1
          have hL4K : (L : ℝ) ≤ 4 * (K : ℝ) := by exact_mod_cast (by dsimp [M] at hM_ge4 hMK ⊢; omega : L ≤ 4 * K)
          have hsqrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < K))
          have hsq_le : Real.sqrt (L : ℝ) ≤ 2 * Real.sqrt (K : ℝ) := by
            calc Real.sqrt (L : ℝ) ≤ Real.sqrt (4 * (K : ℝ)) := Real.sqrt_le_sqrt hL4K
              _ = Real.sqrt (2 ^ 2 * (K : ℝ)) := by norm_num
              _ = 2 * Real.sqrt (K : ℝ) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
          rw [div_le_div_iff₀ hsqrtK_pos hsqrtL_pos]; nlinarith
        have hterm_le : ∀ K ∈ Finset.Ico M (L + 1),
            (((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)).card : ℝ) ≤
              (48 / Real.sqrt (L : ℝ)) * r ^ K := by
          intro K hKmem
          have hbd := hK₀_bd K (le_trans hM_ge_K0 (Finset.mem_Ico.mp hKmem).1)
          have hrK_eq : r ^ K = (2 : ℝ) ^ (α * (K : ℝ)) := by
            dsimp [r, α]; rw [← Real.rpow_natCast ((2 : ℝ) ^ binEntropy (Real.log 2 / Real.log 3)) K, ← Real.rpow_mul (by norm_num)]
          rw [← hrK_eq] at hbd
          exact le_trans hbd (mul_le_mul_of_nonneg_right (hsqrt_4K K hKmem) (by positivity))
        have hsum_ico : (∑ K ∈ Finset.Ico M (L + 1),
            (((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)).card : ℝ)) ≤
            (48 / Real.sqrt (L : ℝ)) * ∑ K ∈ Finset.range (L + 1), r ^ K := by
          have h1 := Finset.sum_le_sum hterm_le
          have h2 : ∑ K ∈ Finset.Ico M (L + 1), (48 / Real.sqrt (L : ℝ)) * r ^ K ≤
              ∑ K ∈ Finset.range (L + 1), (48 / Real.sqrt (L : ℝ)) * r ^ K :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun K hKmem => Finset.mem_range.mpr (Finset.mem_Ico.mp hKmem).2)
              (fun _ _ _ => by positivity)
          have h3 := Finset.mul_sum (Finset.range (L + 1)) (fun K => r ^ K) (48 / Real.sqrt (L : ℝ))
          linarith
        have hgeom : ∑ K ∈ Finset.range (L + 1), r ^ K ≤ (r / (r - 1)) * r ^ L := by
          have hne : r - 1 ≠ 0 := by linarith
          rw [geom_sum_eq hr_gt1.ne', div_le_iff₀ (by linarith : 0 < r - 1)]
          have hrhs : (r / (r - 1)) * r ^ L * (r - 1) = r ^ (L + 1) := by rw [pow_succ']; field_simp [hne]
          linarith
        have hrL_le_X : r ^ L ≤ (X : ℝ) ^ α := by
          have h2L_le_X : ((2 ^ L : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
          have hrL_eq : r ^ L = ((2 ^ L : ℕ) : ℝ) ^ α := by
            dsimp only [r]; rw [← Real.rpow_natCast ((2 : ℝ) ^ α) L, ← Real.rpow_mul (by norm_num),
              mul_comm α (L : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]; norm_cast
          rw [hrL_eq]; exact Real.rpow_le_rpow (Nat.cast_nonneg _) h2L_le_X hα_pos.le
        calc (∑ K ∈ Finset.Ico M (L + 1),
              (((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)).card : ℝ))
            ≤ (48 / Real.sqrt (L : ℝ)) * ∑ K ∈ Finset.range (L + 1), r ^ K := hsum_ico
          _ ≤ (48 / Real.sqrt (L : ℝ)) * ((r / (r - 1)) * r ^ L) := mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ ≤ (48 / Real.sqrt (L : ℝ)) * ((r / (r - 1)) * (X : ℝ) ^ α) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrL_le_X (div_nonneg (by positivity) (by linarith))) (by positivity)
          _ = (48 * (r / (r - 1))) * (X : ℝ) ^ α / Real.sqrt (L : ℝ) := by ring
      have hcomb_final : C₀ * (X : ℝ) ^ α / Real.sqrt (L : ℝ) +
          (48 * (r / (r - 1))) * (X : ℝ) ^ α / Real.sqrt (L : ℝ) ≤ C₁ * (X : ℝ) ^ α / Real.sqrt (L : ℝ) := by
        have hrew : C₀ * (X : ℝ) ^ α / Real.sqrt (L : ℝ) + (48 * (r / (r - 1))) * (X : ℝ) ^ α / Real.sqrt (L : ℝ) =
            (C₀ + 48 * (r / (r - 1))) * ((X : ℝ) ^ α / Real.sqrt (L : ℝ)) := by ring
        rw [hrew, show C₁ * (X : ℝ) ^ α / Real.sqrt (L : ℝ) = C₁ * ((X : ℝ) ^ α / Real.sqrt (L : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      linarith [hcard_split, hlow_bd, hhigh_bd, hcomb_final]
  · let K_wit : ℕ := 25 * 25
    refine ⟨K_wit, Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 27 < 25 * 25), ?_⟩
    have hsqrt : Real.sqrt (K_wit : ℝ) = 25 := by
      rw [show (K_wit : ℝ) = 25 ^ 2 by dsimp [K_wit]; norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num

end CollatzAnalytic.SubExponentialSqrtValleySparsity
