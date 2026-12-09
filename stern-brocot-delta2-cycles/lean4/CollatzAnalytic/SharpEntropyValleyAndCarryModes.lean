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
import CollatzAnalytic.LinearDefectPolyBoxExclusion
import CollatzAnalytic.Tier3CNoSkippingValleyLadder
import CollatzAnalytic.SharpEntropyCarryAndTilt

/-!
# Method 3: Full-Horizon Beukers–Rhin Lock & Exact `H₂(log₃ 2)` Valley Bound

Builds on `CollatzAnalytic.SharpEntropyCarryAndTilt` to prove the unconditional Method-3
strict-valley sparsity upgrades:

1. **`full_shell_strict_valley_forces_two_pow_lt_three_pow`:**
   Every `K`-step non-dropping strict-valley seed in `[2^K, 2^(K+1))` (`K ≥ K₀`) satisfies
   `2^K < 3^(onesTotal K w)` with zero bit-truncation loss via Beukers–Rhin `κ = 13`.
2. **`dyadic_shell_strict_valley_exact_binEntropy_bound`:**
   Proves via Gibbs' inequality that `binEntropy (log 2 / log 3) < 19 / 20`, and bounds
   `IsStrictForeverValley` seeds in `[2^K, 2^(K+1))` by `2 ^ (H₂(log₃ 2) * K)` with unit
   prefactor `1`.
3. **`global_strict_valley_exact_binEntropy_power_saving`:**
   Proves the global log-loss-free power-saving bound `≤ C₀ * X ^ H₂(log₃ 2)` for all `X ≥ 1`
   together with a `> 2^27` strict-savings witness at `X₀ = 2^28`.
-/

namespace CollatzAnalytic.SharpEntropyValleyAndCarryModes

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.LinearDefectPolyBoxExclusion
open CollatzAnalytic.Tier3CNoSkippingValleyLadder

private lemma bernoulli_one_add_le (u : ℝ) (hu0 : 0 ≤ u) :
    ∀ n : ℕ, (n : ℝ) * u ≤ 1 / 2 → (1 + u) ^ n ≤ 1 + 2 * (n : ℝ) * u
  | 0, _ => by norm_num
  | n + 1, hnu => by
      have hn_prev : (n : ℝ) * u ≤ 1 / 2 := by
        have hle : (n : ℝ) * u ≤ ((n + 1 : ℕ) : ℝ) * u :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hu0
        linarith
      have ih := bernoulli_one_add_le u hu0 n hn_prev
      have hmul : (1 + u) ^ (n + 1) ≤ (1 + 2 * (n : ℝ) * u) * (1 + u) := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith)
      have hquad : (1 + 2 * (n : ℝ) * u) * (1 + u) =
          1 + 2 * (n : ℝ) * u + u + 2 * ((n : ℝ) * u) * u := by ring
      have hlast : 2 * ((n : ℝ) * u) * u ≤ u := by nlinarith
      have hrhs : 1 + 2 * (n : ℝ) * u + u + u = 1 + 2 * (((n + 1 : ℕ) : ℝ)) * u := by
        push_cast; ring
      linarith

private lemma two_pow_mul_iterShortcut_le_non_drop (K y₀ : ℕ)
    (hnondrop : ∀ t ≤ K, 2 ^ K ≤ iterShortcut t y₀) :
    let w : ℕ → Bool := fun k => iterShortcut k y₀ % 2 == 1
    ∀ t ≤ K, (2 : ℝ) ^ t * (iterShortcut t y₀ : ℝ) ≤
      (3 : ℝ) ^ (onesTotal t w) * (y₀ : ℝ) *
        (1 + 1 / (3 * (2 : ℝ) ^ K)) ^ (onesTotal t w) := by
  intro w t
  induction t with
  | zero =>
      intro _
      simp [iterShortcut, onesTotal]
  | succ t ih =>
      intro htK
      have ih_t := ih (Nat.le_of_succ_le htK)
      have hlb : (2 : ℝ) ^ K ≤ (iterShortcut t y₀ : ℝ) := by
        exact_mod_cast hnondrop t (Nat.le_of_succ_le htK)
      have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      have h1_le : 1 ≤ (iterShortcut t y₀ : ℝ) / (2 : ℝ) ^ K := (one_le_div h2K_pos).mpr hlb
      rw [iterShortcut_succ_right, onesTotal_succ]
      cases hwt : w t
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        have heven : iterShortcut t y₀ % 2 = 0 := by
          have : (iterShortcut t y₀ % 2 == 1) = false := hwt
          simp only [beq_eq_false_iff_ne, ne_eq] at this
          omega
        have hstep : 2 * shortcutStep (iterShortcut t y₀) = iterShortcut t y₀ := by
          unfold shortcutStep; simp only [heven, ↓reduceIte]; omega
        have hstep_r : (2 : ℝ) * (shortcutStep (iterShortcut t y₀) : ℝ) = (iterShortcut t y₀ : ℝ) := by
          exact_mod_cast hstep
        calc (2 : ℝ) ^ (t + 1) * (shortcutStep (iterShortcut t y₀) : ℝ)
            = (2 : ℝ) ^ t * ((2 : ℝ) * (shortcutStep (iterShortcut t y₀) : ℝ)) := by rw [pow_succ]; ring
          _ = (2 : ℝ) ^ t * (iterShortcut t y₀ : ℝ) := by rw [hstep_r]
          _ ≤ _ := ih_t
      · simp only [↓reduceIte]
        have hne : iterShortcut t y₀ % 2 ≠ 0 := by
          have : (iterShortcut t y₀ % 2 == 1) = true := hwt
          simp only [beq_iff_eq] at this
          omega
        have hstep : 2 * shortcutStep (iterShortcut t y₀) = 3 * iterShortcut t y₀ + 1 := by
          unfold shortcutStep; simp only [hne, ↓reduceIte]; omega
        have hstep_r : (2 : ℝ) * (shortcutStep (iterShortcut t y₀) : ℝ) =
            3 * (iterShortcut t y₀ : ℝ) + 1 := by exact_mod_cast hstep
        have hmul_step : 3 * (iterShortcut t y₀ : ℝ) + 1 ≤
            3 * (1 + 1 / (3 * (2 : ℝ) ^ K)) * (iterShortcut t y₀ : ℝ) := by
          have heq_r : 3 * (1 + 1 / (3 * (2 : ℝ) ^ K)) * (iterShortcut t y₀ : ℝ) =
              3 * (iterShortcut t y₀ : ℝ) + (iterShortcut t y₀ : ℝ) / (2 : ℝ) ^ K := by
            field_simp [h2K_pos.ne']
          linarith
        calc (2 : ℝ) ^ (t + 1) * (shortcutStep (iterShortcut t y₀) : ℝ)
            = (2 : ℝ) ^ t * ((2 : ℝ) * (shortcutStep (iterShortcut t y₀) : ℝ)) := by rw [pow_succ]; ring
          _ = (2 : ℝ) ^ t * (3 * (iterShortcut t y₀ : ℝ) + 1) := by rw [hstep_r]
          _ ≤ (2 : ℝ) ^ t * (3 * (1 + 1 / (3 * (2 : ℝ) ^ K)) * (iterShortcut t y₀ : ℝ)) :=
                mul_le_mul_of_nonneg_left hmul_step (by positivity)
          _ = 3 * (1 + 1 / (3 * (2 : ℝ) ^ K)) * ((2 : ℝ) ^ t * (iterShortcut t y₀ : ℝ)) := by ring
          _ ≤ 3 * (1 + 1 / (3 * (2 : ℝ) ^ K)) *
                ((3 : ℝ) ^ onesTotal t w * (y₀ : ℝ) *
                  (1 + 1 / (3 * (2 : ℝ) ^ K)) ^ onesTotal t w) :=
                mul_le_mul_of_nonneg_left ih_t (by positivity)
          _ = (3 : ℝ) ^ (onesTotal t w + 1) * (y₀ : ℝ) *
                (1 + 1 / (3 * (2 : ℝ) ^ K)) ^ (onesTotal t w + 1) := by
                rw [pow_succ, pow_succ]; ring

private lemma onesTotal_le_len (K : ℕ) (w : ℕ → Bool) : onesTotal K w ≤ K := by
  unfold onesTotal
  exact le_trans (Finset.card_filter_le (Finset.range K) (fun i => w i = true)) (by simp)

private lemma nat_le_two_pow_self (K : ℕ) : K ≤ 2 ^ K := by
  induction K with
  | zero => simp
  | succ k ih =>
      rw [pow_succ]
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      omega

private lemma log_one_add_le (x : ℝ) (hx : -1 < x) : Real.log (1 + x) ≤ x :=
  (Real.log_le_iff_le_exp (by linarith)).mpr (by linarith [Real.add_one_le_exp x])

theorem full_shell_strict_valley_forces_two_pow_lt_three_pow :
    ∃ K₀ : ℕ, 3 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      ∀ y₀ : ℕ, 2 ^ K ≤ y₀ → y₀ < 2 ^ (K + 1) → IsStrictForeverValley y₀ →
        2 ^ K < 3 ^ onesTotal K (fun k => iterShortcut k y₀ % 2 == 1) := by
  rcases linear_form_two_log_kappa13_unconditional with ⟨C₁₃, hC₁₃⟩
  have hC13_pos : 0 < C₁₃ := hC₁₃.2.1
  have h13_meas := hC₁₃.2.2
  have htend : Filter.Tendsto (fun K : ℕ => (K : ℝ) ^ 14 / (2 : ℝ) ^ K) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 14 (by norm_num : (1 : ℝ) < 2)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨K₁, hK₁⟩ := htend (1 / (2 * C₁₃ + 1)) (by positivity)
  refine ⟨max 3 K₁, le_max_left _ _, ?_⟩
  intro K hK y₀ hlo _hhi hval
  have hK3 : 3 ≤ K := le_trans (le_max_left 3 K₁) hK
  have hKK1 : K₁ ≤ K := le_trans (le_max_right 3 K₁) hK
  by_contra hnot
  have hle32 : 3 ^ onesTotal K (fun k => iterShortcut k y₀ % 2 == 1) ≤ 2 ^ K := Nat.not_lt.mp hnot
  let w : ℕ → Bool := fun k => iterShortcut k y₀ % 2 == 1
  let A : ℕ := onesTotal K w
  have hA_le_K : A ≤ K := onesTotal_le_len K w
  have hnondrop : ∀ t ≤ K, 2 ^ K ≤ iterShortcut t y₀ := by
    intro t _
    cases t with
    | zero => exact hlo
    | succ m => exact le_trans hlo (Nat.le_of_lt (hval (m + 1) (by omega)))
  have hprod := two_pow_mul_iterShortcut_le_non_drop K y₀ hnondrop K le_rfl
  have hy_lt : (y₀ : ℝ) < (iterShortcut K y₀ : ℝ) := by
    exact_mod_cast hval K (by omega)
  have hy_pos : (0 : ℝ) < (y₀ : ℝ) := by
    have : 1 ≤ y₀ := le_trans (Nat.one_le_pow K 2 (by decide)) hlo
    exact_mod_cast this
  have h2K_lt : (2 : ℝ) ^ K < (3 : ℝ) ^ A * (1 + 1 / (3 * (2 : ℝ) ^ K)) ^ A := by
    have hlt_mul : (2 : ℝ) ^ K * (y₀ : ℝ) < (2 : ℝ) ^ K * (iterShortcut K y₀ : ℝ) :=
      mul_lt_mul_of_pos_left hy_lt (by positivity)
    have hcomb := lt_of_lt_of_le hlt_mul hprod
    have hlt_rew : (2 : ℝ) ^ K * (y₀ : ℝ) <
        ((3 : ℝ) ^ A * (1 + 1 / (3 * (2 : ℝ) ^ K)) ^ A) * (y₀ : ℝ) := by linarith
    exact lt_of_mul_lt_mul_right hlt_rew hy_pos.le
  have hAu_le : (A : ℝ) * (1 / (3 * (2 : ℝ) ^ K)) ≤ 1 / 2 := by
    have hK2K : (K : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast nat_le_two_pow_self K
    have hAK : (A : ℝ) ≤ (K : ℝ) := by exact_mod_cast hA_le_K
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    calc (A : ℝ) * (1 / (3 * (2 : ℝ) ^ K)) ≤ (K : ℝ) / (3 * (2 : ℝ) ^ K) := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right hAK (by positivity)
      _ ≤ (2 : ℝ) ^ K / (3 * (2 : ℝ) ^ K) := div_le_div_of_nonneg_right hK2K (by positivity)
      _ = 1 / 3 := by field_simp [h2pos.ne']
      _ ≤ 1 / 2 := by norm_num
  have hbern := bernoulli_one_add_le (1 / (3 * (2 : ℝ) ^ K)) (by positivity) A hAu_le
  have h3A_pos : (0 : ℝ) < (3 : ℝ) ^ A := by positivity
  have hratio_lt : (2 : ℝ) ^ K / (3 : ℝ) ^ A < 1 + 2 * (K : ℝ) / (3 * (2 : ℝ) ^ K) := by
    have hlt1 : (2 : ℝ) ^ K / (3 : ℝ) ^ A < (1 + 1 / (3 * (2 : ℝ) ^ K)) ^ A :=
      (div_lt_iff₀ h3A_pos).mpr (by linarith [h2K_lt])
    have hAK : (A : ℝ) ≤ (K : ℝ) := by exact_mod_cast hA_le_K
    have h2_le : 1 + 2 * (A : ℝ) * (1 / (3 * (2 : ℝ) ^ K)) ≤ 1 + 2 * (K : ℝ) / (3 * (2 : ℝ) ^ K) := by
      have : 2 * (A : ℝ) * (1 / (3 * (2 : ℝ) ^ K)) ≤ 2 * (K : ℝ) * (1 / (3 * (2 : ℝ) ^ K)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith [show 2 * (K : ℝ) * (1 / (3 * (2 : ℝ) ^ K)) = 2 * (K : ℝ) / (3 * (2 : ℝ) ^ K) by ring]
    exact lt_of_lt_of_le (lt_of_lt_of_le hlt1 hbern) h2_le
  have hne32 : 3 ^ A ≠ 2 ^ K := by
    intro heq
    have h2 : 2 ∣ 2 ^ K := dvd_pow_self 2 (by omega)
    rw [← heq] at h2
    have hmod : (3 ^ A) % 2 = 1 := by
      induction A with
      | zero => simp
      | succ n ih => rw [pow_succ]; omega
    omega
  have hlt32_nat : 3 ^ A < 2 ^ K := lt_of_le_of_ne hle32 hne32
  have hlt32 : (3 : ℝ) ^ A < (2 : ℝ) ^ K := by exact_mod_cast hlt32_nat
  have hdiff_pos : 0 < (K : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 := by
    have hlog_lt := Real.log_lt_log h3A_pos hlt32
    rw [Real.log_pow, Real.log_pow] at hlog_lt
    linarith
  have hdiff_le : (K : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 ≤ 2 * (K : ℝ) / (3 * (2 : ℝ) ^ K) := by
    have heq_log : (K : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 = Real.log ((2 : ℝ) ^ K / (3 : ℝ) ^ A) := by
      rw [Real.log_div (by positivity) h3A_pos.ne', Real.log_pow, Real.log_pow]
    rw [heq_log]
    have hmono := Real.log_le_log (div_pos (by positivity) h3A_pos) hratio_lt.le
    have hgt : -1 < 2 * (K : ℝ) / (3 * (2 : ℝ) ^ K) := by
      have : (0 : ℝ) ≤ 2 * (K : ℝ) / (3 * (2 : ℝ) ^ K) := by positivity
      linarith
    exact le_trans hmono (log_one_add_le _ hgt)
  have hm := h13_meas K A (by omega) hA_le_K
  rw [abs_of_pos hdiff_pos] at hm
  have hprod_le : ((K : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) * (C₁₃ * (K : ℝ) ^ 13) ≤
      (2 * (K : ℝ) / (3 * (2 : ℝ) ^ K)) * (C₁₃ * (K : ℝ) ^ 13) :=
    mul_le_mul_of_nonneg_right hdiff_le (by positivity)
  have h1_le_frac : (1 : ℝ) ≤ (2 * C₁₃ * (K : ℝ) ^ 14) / (3 * (2 : ℝ) ^ K) := by
    have hm' : (1 : ℝ) ≤ ((K : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) * (C₁₃ * (K : ℝ) ^ 13) := by
      simpa using hm
    calc (1 : ℝ) ≤ ((K : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) * (C₁₃ * (K : ℝ) ^ 13) := hm'
      _ ≤ (2 * (K : ℝ) / (3 * (2 : ℝ) ^ K)) * (C₁₃ * (K : ℝ) ^ 13) := hprod_le
      _ = (2 * C₁₃ * (K : ℝ) ^ 14) / (3 * (2 : ℝ) ^ K) := by ring
  have hsmall := hK₁ K hKK1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
  have hcontr : (2 * C₁₃ * (K : ℝ) ^ 14) / (3 * (2 : ℝ) ^ K) < 1 := by
    have hmul1 : 2 * C₁₃ * ((K : ℝ) ^ 14 / (2 : ℝ) ^ K) < 2 * C₁₃ * (1 / (2 * C₁₃ + 1)) :=
      mul_lt_mul_of_pos_left hsmall (by positivity)
    have hlt_one : 2 * C₁₃ * (1 / (2 * C₁₃ + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]; linarith
    have hdiv3 : (2 * C₁₃ * (K : ℝ) ^ 14) / (3 * (2 : ℝ) ^ K) ≤
        2 * C₁₃ * ((K : ℝ) ^ 14 / (2 : ℝ) ^ K) := by
      have : 2 * C₁₃ * ((K : ℝ) ^ 14 / (2 : ℝ) ^ K) =
          (2 * C₁₃ * (K : ℝ) ^ 14) / (2 : ℝ) ^ K := by ring
      rw [this]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith [show (0 : ℝ) < (2 : ℝ) ^ K by positivity])
    exact lt_of_le_of_lt hdiv3 (lt_trans hmul1 hlt_one)
  linarith

private lemma binEntropy_log2_div_log3_lt : binEntropy (Real.log 2 / Real.log 3) < 19 / 20 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlt23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  set p : ℝ := Real.log 2 / Real.log 3
  have hp0 : 0 < p := div_pos hlog2 hlog3
  have hp1 : p < 1 := (div_lt_one hlog3).mpr hlt23
  have h1mp0 : 0 < 1 - p := by linarith
  have hgl1 : Real.log ((12 / 19 : ℝ) / p) ≤ (12 / 19 : ℝ) / p - 1 := by
    have heq : (12 / 19 : ℝ) / p = 1 + ((12 / 19 : ℝ) / p - 1) := by ring
    have hgt : -1 < (12 / 19 : ℝ) / p - 1 := by
      have : 0 < (12 / 19 : ℝ) / p := div_pos (by norm_num) hp0
      linarith
    have h := log_one_add_le ((12 / 19 : ℝ) / p - 1) hgt
    rwa [← heq] at h
  have hgl2 : Real.log ((7 / 19 : ℝ) / (1 - p)) ≤ (7 / 19 : ℝ) / (1 - p) - 1 := by
    have heq : (7 / 19 : ℝ) / (1 - p) = 1 + ((7 / 19 : ℝ) / (1 - p) - 1) := by ring
    have hgt : -1 < (7 / 19 : ℝ) / (1 - p) - 1 := by
      have : 0 < (7 / 19 : ℝ) / (1 - p) := div_pos (by norm_num) h1mp0
      linarith
    have h := log_one_add_le ((7 / 19 : ℝ) / (1 - p) - 1) hgt
    rwa [← heq] at h
  have hsum_nonpos : p * Real.log ((12 / 19 : ℝ) / p) + (1 - p) * Real.log ((7 / 19 : ℝ) / (1 - p)) ≤ 0 := by
    have h1 : p * Real.log ((12 / 19 : ℝ) / p) ≤ p * ((12 / 19 : ℝ) / p - 1) :=
      mul_le_mul_of_nonneg_left hgl1 hp0.le
    have h2 : (1 - p) * Real.log ((7 / 19 : ℝ) / (1 - p)) ≤ (1 - p) * ((7 / 19 : ℝ) / (1 - p) - 1) :=
      mul_le_mul_of_nonneg_left hgl2 h1mp0.le
    have hrhs : p * ((12 / 19 : ℝ) / p - 1) + (1 - p) * ((7 / 19 : ℝ) / (1 - p) - 1) = 0 := by
      field_simp [hp0.ne', h1mp0.ne']; ring
    linarith
  have hlog_div1 : Real.log ((12 / 19 : ℝ) / p) = Real.log (12 / 19) - Real.log p :=
    Real.log_div (by norm_num) hp0.ne'
  have hlog_div2 : Real.log ((7 / 19 : ℝ) / (1 - p)) = Real.log (7 / 19) - Real.log (1 - p) :=
    Real.log_div (by norm_num) h1mp0.ne'
  rw [hlog_div1, hlog_div2] at hsum_nonpos
  have hdecomp : Real.log (12 / 19) = Real.log (12 / 7) + Real.log (7 / 19) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h197 : -Real.log (7 / 19) = Real.log (19 / 7) := by
    rw [← Real.log_inv]; norm_num
  rw [hdecomp] at hsum_nonpos
  have hent_le : -p * Real.log p - (1 - p) * Real.log (1 - p) ≤
      Real.log (19 / 7) - p * Real.log (12 / 7) := by
    linarith [hsum_nonpos, h197]
  have hr1 : 202 * Real.log (19 / 7) < 291 * Real.log 2 := by
    have gr1 : ((((19 / 7 : ℝ) ^ 2) ^ 10) ^ 10 * (19 / 7 : ℝ) ^ 2) <
        ((((2 : ℝ) ^ 3) ^ 10) ^ 9 * (2 : ℝ) ^ 21) := by norm_num
    have h := Real.log_lt_log (by positivity) gr1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_pow, Real.log_pow, Real.log_pow] at h
    linarith
  have hr2 : 991 * Real.log 3 < 2020 * Real.log (12 / 7) := by
    have gr2 : ((((3 : ℝ) ^ 10) ^ 9) ^ 11 * (3 : ℝ)) <
        ((((12 / 7 : ℝ) ^ 10) ^ 10) ^ 20 * (12 / 7 : ℝ) ^ 20) := by norm_num
    have h := Real.log_lt_log (by positivity) gr2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_pow, Real.log_pow, Real.log_pow] at h
    linarith
  have hp_mul : p * Real.log 3 = Real.log 2 := div_mul_cancel₀ _ hlog3.ne'
  have hp_log127 : (991 / 2020 : ℝ) * Real.log 2 < p * Real.log (12 / 7) := by
    have h1 : 991 * (p * Real.log 3) < 2020 * (p * Real.log (12 / 7)) := by
      have hm := mul_lt_mul_of_pos_left hr2 hp0
      linarith
    rw [hp_mul] at h1
    linarith
  have h197_lt : Real.log (19 / 7) < (291 / 202 : ℝ) * Real.log 2 := by linarith
  have hnum_lt : -p * Real.log p - (1 - p) * Real.log (1 - p) < (19 / 20 : ℝ) * Real.log 2 := by
    have hcomb := lt_of_le_of_lt hent_le (sub_lt_sub h197_lt hp_log127)
    linarith
  unfold binEntropy
  change (-p * Real.log p - (1 - p) * Real.log (1 - p)) / Real.log 2 < 19 / 20
  exact (div_lt_iff₀ hlog2).mpr hnum_lt

private lemma iterShortcut_parity_inj_on_shell (K y₁ y₂ : ℕ)
    (hy₁_lo : 2 ^ K ≤ y₁) (hy₁_hi : y₁ < 2 ^ (K + 1))
    (hy₂_lo : 2 ^ K ≤ y₂) (hy₂_hi : y₂ < 2 ^ (K + 1))
    (hw : ∀ i < K, (iterShortcut i y₁ % 2 == 1) = (iterShortcut i y₂ % 2 == 1)) :
    y₁ = y₂ := by
  wlog hle : y₁ ≤ y₂ generalizing y₁ y₂
  · exact (this y₂ y₁ hy₂_lo hy₂_hi hy₁_lo hy₁_hi
      (fun i hi => (hw i hi).symm) (le_of_not_ge hle)).symm
  let w₁ : ℕ → Bool := fun k => iterShortcut k y₁ % 2 == 1
  let w₂ : ℕ → Bool := fun k => iterShortcut k y₂ % 2 == 1
  have hb₁ := collatz_block_eq_wordC K w₁ (fun k => iterShortcut k y₁)
    (fun k _ => by rw [iterShortcut_succ_right]; exact isCollatzStep_shortcutStep _)
  have hb₂ := collatz_block_eq_wordC K w₂ (fun k => iterShortcut k y₂)
    (fun k _ => by rw [iterShortcut_succ_right]; exact isCollatzStep_shortcutStep _)
  have h0₁ : iterShortcut 0 y₁ = y₁ := rfl
  have h0₂ : iterShortcut 0 y₂ = y₂ := rfl
  rw [h0₁] at hb₁
  rw [h0₂] at hb₂
  have ho_eq : onesTotal K w₁ = onesTotal K w₂ := by
    unfold onesTotal
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]
    exact and_congr_right fun hi => by simp only [w₁, w₂, hw i hi]
  have hc_eq : wordC K w₁ = wordC K w₂ := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkK : k < K := Finset.mem_range.mp hk
    have hwk : w₁ k = w₂ k := hw k hkK
    have hoa : onesAfter K w₁ k = onesAfter K w₂ k := by
      unfold onesAfter
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_Ioo]
      exact and_congr_right fun hi => by simp only [w₁, w₂, hw i hi.2]
    simp only [hwk, hoa]
  rw [← ho_eq, ← hc_eq] at hb₂
  have h2pow : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by rw [pow_succ]; ring
  have hdiff_lt : y₂ - y₁ < 2 ^ K := by omega
  have hy_le : 2 ^ K * iterShortcut K y₁ ≤ 2 ^ K * iterShortcut K y₂ := by
    rw [hb₁, hb₂]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hle) _
  have hk_le : iterShortcut K y₁ ≤ iterShortcut K y₂ :=
    Nat.le_of_mul_le_mul_left hy_le (pow_pos (by decide : 0 < 2) K)
  have h3a_mul : 3 ^ onesTotal K w₁ * (y₂ - y₁) = 2 ^ K * (iterShortcut K y₂ - iterShortcut K y₁) := by
    have hsub1 : 3 ^ onesTotal K w₁ * y₁ + 3 ^ onesTotal K w₁ * (y₂ - y₁) =
        3 ^ onesTotal K w₁ * y₂ := by rw [← Nat.mul_add, Nat.add_sub_of_le hle]
    have hsub2 : 2 ^ K * iterShortcut K y₁ + 2 ^ K * (iterShortcut K y₂ - iterShortcut K y₁) =
        2 ^ K * iterShortcut K y₂ := by rw [← Nat.mul_add, Nat.add_sub_of_le hk_le]
    omega
  have hdvd : 2 ^ K ∣ 3 ^ onesTotal K w₁ * (y₂ - y₁) := ⟨iterShortcut K y₂ - iterShortcut K y₁, h3a_mul⟩
  have hcop : Nat.Coprime (2 ^ K) (3 ^ onesTotal K w₁) :=
    (Nat.coprime_two_left.mpr (by decide : Odd 3)).pow K _
  have hdvd_diff : 2 ^ K ∣ (y₂ - y₁) := hcop.dvd_of_dvd_mul_left hdvd
  have hz : y₂ - y₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff hdiff_lt
  omega

theorem dyadic_shell_strict_valley_exact_binEntropy_bound :
    binEntropy (Real.log 2 / Real.log 3) < 19 / 20 ∧
    ∃ K₀ : ℕ, 3 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      ((((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter
          (fun y => IsStrictForeverValley y)).card : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ)) := by
  refine ⟨binEntropy_log2_div_log3_lt, ?_⟩
  rcases full_shell_strict_valley_forces_two_pow_lt_three_pow with ⟨K₀, hK₀3, hK₀⟩
  refine ⟨K₀, hK₀3, ?_⟩
  intro K hKK₀
  have hK3 : 3 ≤ K := le_trans hK₀3 hKK₀
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set p : ℝ := Real.log 2 / Real.log 3
  have hp_gt_half : 1 / 2 < p := by
    have h23 : Real.log 3 < 2 * Real.log 2 := by
      have h := Real.log_lt_log (by norm_num) (by norm_num : (3 : ℝ) < 2 ^ 2)
      rwa [Real.log_pow] at h
    dsimp [p]
    rw [lt_div_iff₀ hlog3]
    linarith
  have hp_lt_twothird : p < 2 / 3 := by
    have h89 : 3 * Real.log 2 < 2 * Real.log 3 := by
      have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2 ^ 3) (by norm_num : (2 : ℝ) ^ 3 < 3 ^ 2)
      rwa [Real.log_pow, Real.log_pow] at h
    dsimp [p]
    rw [div_lt_iff₀ hlog3]
    linarith
  let r : ℕ := Nat.floor ((1 - p) * (K : ℝ))
  have hr_pos : 0 < r := by
    have hge1 : (1 : ℝ) ≤ (1 - p) * (K : ℝ) := by
      have hK_ge3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK3
      nlinarith
    exact Nat.floor_pos.mpr hge1
  have h2r_le_K : 2 * r ≤ K := by
    have h1mp_nn : 0 ≤ (1 - p) * (K : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have hr_le : (r : ℝ) ≤ (1 - p) * (K : ℝ) := Nat.floor_le h1mp_nn
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have h2r_lt : (2 : ℝ) * (r : ℝ) < (K : ℝ) := by nlinarith
    have h2r_nat : (2 * r : ℕ) < K := by exact_mod_cast h2r_lt
    omega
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
      have h2_lt_3 := hK₀ K hKK₀ y hy_lo hy_hi hy_val
      have hlog_lt : (K : ℝ) * Real.log 2 < (onesTotal K w : ℝ) * Real.log 3 := by
        have hr_lt : (2 : ℝ) ^ K < (3 : ℝ) ^ onesTotal K w := by exact_mod_cast h2_lt_3
        have hl := Real.log_lt_log (by positivity) hr_lt
        rwa [Real.log_pow, Real.log_pow] at hl
      have hpK_lt_A : p * (K : ℝ) < (onesTotal K w : ℝ) := by
        dsimp [p]; rw [div_mul_eq_mul_div, div_lt_iff₀ hlog3]; linarith
      have hZ_sum : (Z y).card + onesTotal K w = K := by
        let f_fin := Finset.univ.filter (fun i : Fin K => w i.val = true)
        have hpart : (Z y).card + f_fin.card = K := by
          have hdisj : Disjoint (Z y) f_fin := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            simp only [Z, f_fin, w, Finset.mem_filter] at hi1 hi2
            rw [hi1.2] at hi2
            exact Bool.false_ne_true hi2.2
          have hunion : Z y ∪ f_fin = Finset.univ := by
            ext i
            simp only [Z, f_fin, w, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            cases (iterShortcut i.val y % 2 == 1) <;> simp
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
        have hZ_lt : ((Z y).card : ℝ) < (1 - p) * (K : ℝ) := by
          have hcast : ((Z y).card : ℝ) + (onesTotal K w : ℝ) = (K : ℝ) := by exact_mod_cast hZ_sum
          linarith
        exact Nat.le_floor hZ_lt.le
      exact Finset.mem_biUnion.mpr ⟨(Z y).card, Finset.mem_range.mpr (Nat.lt_succ_of_le hZ_le_r),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
    · intro y₁ hy₁ y₂ hy₂ hZeq
      simp only [S_shell, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ico] at hy₁ hy₂
      refine iterShortcut_parity_inj_on_shell K y₁ y₂ hy₁.1.1 hy₁.1.2 hy₂.1.1 hy₂.1.2 ?_
      intro i hiK
      let iFin : Fin K := ⟨i, hiK⟩
      have hmem : (iFin ∈ Z y₁) ↔ (iFin ∈ Z y₂) := by rw [hZeq]
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      cases h1 : (iterShortcut i y₁ % 2 == 1) <;> cases h2 : (iterShortcut i y₂ % 2 == 1)
      · rfl
      · exfalso
        have : (iterShortcut iFin.val y₁ % 2 == 1) = false := h1
        have := hmem.mp this
        simp [iFin, h2] at this
      · exfalso
        have : (iterShortcut iFin.val y₂ % 2 == 1) = false := h2
        have := hmem.mpr this
        simp [iFin, h1] at this
      · rfl
  have hB_card : B_ham.card = ∑ j ∈ Finset.range (r + 1), Nat.choose K j := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [Finset.card_powersetCard, Fintype.card_fin]
    · intro j₁ _ j₂ _ hne
      exact Finset.disjoint_left.mpr fun s hs₁ hs₂ =>
        hne (by rw [Finset.mem_powersetCard] at hs₁ hs₂; exact hs₁.2.symm.trans hs₂.2)
  have hham := hamming_ball_card_le_exp_binEntropy K r hr_pos h2r_le_K
  have hS_le_rK : (S_shell.card : ℝ) ≤ (2 : ℝ) ^ ((K : ℝ) * binEntropy ((r : ℝ) / (K : ℝ))) := by
    have h1 : (S_shell.card : ℝ) ≤ (B_ham.card : ℝ) := by exact_mod_cast hS_card
    have h2 : (B_ham.card : ℝ) = ∑ j ∈ Finset.range (r + 1), (Nat.choose K j : ℝ) := by
      exact_mod_cast hB_card
    linarith [h1, h2, hham]
  have hrK_pos : 0 < (r : ℝ) / (K : ℝ) :=
    div_pos (by exact_mod_cast hr_pos) (by exact_mod_cast (by omega : 0 < K))
  have hrK_le : (r : ℝ) / (K : ℝ) ≤ 1 - p := by
    have h1mp_nn : 0 ≤ (1 - p) * (K : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have hr_le : (r : ℝ) ≤ (1 - p) * (K : ℝ) := Nat.floor_le h1mp_nn
    exact (div_le_iff₀ (by exact_mod_cast (by omega : 0 < K))).mpr hr_le
  have hent_symm : ∀ x : ℝ, binEntropy (1 - x) = binEntropy x := by
    intro x
    unfold binEntropy
    have h1 : 1 - (1 - x) = x := by ring
    rw [h1]
    ring
  have hent_mono : binEntropy ((r : ℝ) / (K : ℝ)) ≤ binEntropy p := by
    rw [← hent_symm ((r : ℝ) / (K : ℝ))]
    have hp_lt1 : p < 1 := by linarith
    exact binEntropy_strictAntiOn.antitoneOn
      ⟨by linarith, hp_lt1⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hexp_le : (2 : ℝ) ^ ((K : ℝ) * binEntropy ((r : ℝ) / (K : ℝ))) ≤
      (2 : ℝ) ^ (binEntropy p * (K : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (K : ℝ) * binEntropy ((r : ℝ) / (K : ℝ)) ≤ (K : ℝ) * binEntropy p :=
      mul_le_mul_of_nonneg_left hent_mono (Nat.cast_nonneg _)
    linarith
  exact hS_le_rK.trans hexp_le

theorem global_strict_valley_exact_binEntropy_power_saving :
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ X : ℕ, 1 ≤ X →
      ((((Finset.Icc 1 X).filter (fun y => IsStrictForeverValley y)).card : ℕ) : ℝ) ≤
        C₀ * (X : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3))) ∧
    (∃ X₀ : ℕ, 2 ^ 27 < X₀ ∧
      (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * 28) <
        (2 : ℝ) ^ ((19 / 20 : ℝ) * 28)) := by
  rcases dyadic_shell_strict_valley_exact_binEntropy_bound with ⟨hlt19, K₀, hK₀3, hshell⟩
  let α : ℝ := binEntropy (Real.log 2 / Real.log 3)
  have hα_pos : 0 < α := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlt23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
    set p : ℝ := Real.log 2 / Real.log 3
    have hp0 : 0 < p := div_pos hlog2 hlog3
    have hp1 : p < 1 := (div_lt_one hlog3).mpr hlt23
    have hl1 : Real.log p < 0 := Real.log_neg hp0 hp1
    have hl2 : Real.log (1 - p) < 0 := Real.log_neg (by linarith) (by linarith)
    dsimp only [α]
    unfold binEntropy
    change 0 < (-p * Real.log p - (1 - p) * Real.log (1 - p)) / Real.log 2
    exact div_pos (by nlinarith) hlog2
  let r : ℝ := (2 : ℝ) ^ α
  have hr_gt1 : 1 < r := Real.one_lt_rpow (by norm_num) hα_pos
  let C₀ : ℝ := (2 ^ K₀ : ℝ) + r / (r - 1)
  have hC₀_pos : 0 < C₀ := by
    have : 0 < r / (r - 1) := div_pos (by positivity) (by linarith)
    positivity
  refine ⟨⟨C₀, hC₀_pos, ?_⟩, ?_⟩
  · intro X hX1
    let L : ℕ := Nat.log 2 X
    let pre : Finset ℕ := (Finset.Ico 1 (2 ^ K₀)).filter (fun y => IsStrictForeverValley y)
    let shells : Finset ℕ := (Finset.Icc K₀ L).biUnion
      (fun K => (Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y))
    have hcov : (Finset.Icc 1 X).filter (fun y => IsStrictForeverValley y) ⊆ pre ∪ shells := by
      intro y hy
      rw [Finset.mem_filter, Finset.mem_Icc] at hy
      rcases hy with ⟨⟨hy1, hyX⟩, hy_val⟩
      rw [Finset.mem_union]
      by_cases hyK0 : y < 2 ^ K₀
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hy1, hyK0⟩, hy_val⟩)
      · right
        have hK₀_le_y : 2 ^ K₀ ≤ y := Nat.not_lt.mp hyK0
        let Ky : ℕ := Nat.log 2 y
        have hKy_lo : 2 ^ Ky ≤ y := Nat.pow_log_le_self 2 (by omega)
        have hKy_hi : y < 2 ^ (Ky + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) y
        have hK₀_le_Ky : K₀ ≤ Ky := Nat.le_log_of_pow_le (by decide : 1 < 2) hK₀_le_y
        have hKy_le_L : Ky ≤ L := Nat.log_mono_right hyX
        exact Finset.mem_biUnion.mpr ⟨Ky, Finset.mem_Icc.mpr ⟨hK₀_le_Ky, hKy_le_L⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hKy_lo, hKy_hi⟩, hy_val⟩⟩
    have hcard_le : (((Finset.Icc 1 X).filter (fun y => IsStrictForeverValley y)).card : ℝ) ≤
        (pre.card : ℝ) + ∑ K ∈ Finset.Icc K₀ L,
          (((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)).card : ℝ) := by
      have hsub := Finset.card_le_card hcov
      have hunion := le_trans hsub (Finset.card_union_le pre shells)
      have hbi : shells.card ≤ ∑ K ∈ Finset.Icc K₀ L,
          ((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)).card :=
        Finset.card_biUnion_le
      exact_mod_cast le_trans hunion (Nat.add_le_add_left hbi pre.card)
    have hpre_le : (pre.card : ℝ) ≤ (2 ^ K₀ : ℝ) := by
      have h1 : pre.card ≤ (Finset.Ico 1 (2 ^ K₀)).card := Finset.card_filter_le _ _
      have h2 : (Finset.Ico 1 (2 ^ K₀)).card ≤ 2 ^ K₀ := by
        rw [Nat.card_Ico]; exact Nat.sub_le _ _
      exact_mod_cast le_trans h1 h2
    have hshells_le : ∑ K ∈ Finset.Icc K₀ L,
          (((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)).card : ℝ) ≤
        ∑ K ∈ Finset.range (L + 1), r ^ K := by
      calc ∑ K ∈ Finset.Icc K₀ L,
            (((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)).card : ℝ)
          ≤ ∑ K ∈ Finset.Icc K₀ L, (2 : ℝ) ^ (α * (K : ℝ)) := by
            refine Finset.sum_le_sum fun K hK => ?_
            rw [Finset.mem_Icc] at hK
            exact hshell K hK.1
        _ = ∑ K ∈ Finset.Icc K₀ L, r ^ K := by
            refine Finset.sum_congr rfl fun K _ => ?_
            dsimp only [r]
            rw [← Real.rpow_natCast ((2 : ℝ) ^ α) K, ← Real.rpow_mul (by norm_num)]
        _ ≤ ∑ K ∈ Finset.range (L + 1), r ^ K := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro K hK
            rw [Finset.mem_Icc] at hK
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le hK.2)
    have hgeom : ∑ K ∈ Finset.range (L + 1), r ^ K ≤ (r / (r - 1)) * r ^ L := by
      have hne : r - 1 ≠ 0 := by linarith
      rw [geom_sum_eq hr_gt1.ne']
      have hpos_r1 : 0 < r - 1 := by linarith
      rw [div_le_iff₀ hpos_r1]
      have hlhs : r ^ (L + 1) - 1 ≤ r ^ (L + 1) := by linarith
      have hrhs : (r / (r - 1)) * r ^ L * (r - 1) = r ^ (L + 1) := by
        rw [pow_succ']; field_simp [hne]
      linarith
    have hrL_le_X : r ^ L ≤ (X : ℝ) ^ α := by
      have h2L_le_X : ((2 ^ L : ℕ) : ℝ) ≤ (X : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
      have hrL_eq : r ^ L = ((2 ^ L : ℕ) : ℝ) ^ α := by
        dsimp only [r]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ α) L, ← Real.rpow_mul (by norm_num),
          mul_comm α (L : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
        norm_cast
      rw [hrL_eq]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) h2L_le_X hα_pos.le
    have hX_ge_one : (1 : ℝ) ≤ (X : ℝ) ^ α :=
      Real.one_le_rpow (by exact_mod_cast hX1) hα_pos.le
    calc (((Finset.Icc 1 X).filter (fun y => IsStrictForeverValley y)).card : ℝ)
        ≤ (2 ^ K₀ : ℝ) + (r / (r - 1)) * (X : ℝ) ^ α := by
          have hmul_r : (r / (r - 1)) * r ^ L ≤ (r / (r - 1)) * (X : ℝ) ^ α :=
            mul_le_mul_of_nonneg_left hrL_le_X (div_nonneg (by positivity) (by linarith))
          linarith
      _ ≤ (2 ^ K₀ : ℝ) * (X : ℝ) ^ α + (r / (r - 1)) * (X : ℝ) ^ α := by
          have : (2 ^ K₀ : ℝ) ≤ (2 ^ K₀ : ℝ) * (X : ℝ) ^ α :=
            le_mul_of_one_le_right (by positivity) hX_ge_one
          linarith
      _ = C₀ * (X : ℝ) ^ α := by ring
  · refine ⟨2 ^ 28, by decide, ?_⟩
    rw [Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
    linarith [hlt19]

end CollatzAnalytic.SharpEntropyValleyAndCarryModes
