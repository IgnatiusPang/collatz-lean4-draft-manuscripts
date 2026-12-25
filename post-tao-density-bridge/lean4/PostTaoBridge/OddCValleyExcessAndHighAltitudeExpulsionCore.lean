/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PostTaoBridge.OddCSubUnitSummabilityAndMahlerTailCore
import PostTaoBridge.OddCSuffixMinAscRunAndRemainderOscillationCore
import PostTaoBridge.OddCSuffixMinRepulsionAndMinBoundCore

/-!
# Odd-`c` Valley-to-Valley Excess Recurrence, Sub-Unit Peak-Drop Ceiling, & Arbitrary-Altitude Expulsion (`#245`)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) Wall-2 upgrades across **every odd `c ≥ 1`
with `3 ∤ c`**, removing both `TaoAlmostAllArbitrarilySmall` and `β = 1`:

1. **Exact odd-`c` valley-to-valley excess recurrence (`odd_c_valley_to_valley_excess_recurrence`):**
   Across every `h`-step `a = 1` ascending climb to peak exponent `d ≥ 2`,
   `2^(h - 1 + d) * (R_{N + h} - c) = 3^h * (R_N - c) - c * 2^(h - 1) * (2^d - 2)` and
   `c * (2 / 3)^h * (2^(d - 1) - 1) < R_N - c`.
2. **Unconditional sub-unit `o(u_N^{19/20})` peak-drop ceiling & global weighted peak-drop series
   (`odd_c_sub_unit_peak_drop_ceiling_and_series`):**
   Eventually at every suffix minimum `N`, `(2 : ℝ) ^ a_N ≤ ε * u_N^{19/20} + 2` and
   `(2 / 3)^h * (2^(d - 1) - 1) ≤ ε * u_N^{19/20}`, and globally
   `∑' t, (2^{a_t} - 2) / (u_t + c) ≤ 3 * α_c(u) / (c * (u_0 + c))`.
3. **Universal `(M, η)` arbitrary-altitude cycle expulsion dichotomy
   (`odd_c_cycle_arbitrary_altitude_expulsion_dichotomy`):**
   Generalises `#244`'s fixed `(M = 35, η = 3/4)` floor to every `M ≥ 1` and `η ∈ (0, 1)`,
   covering `#543`'s parametric `k`-checkpoint regime `η = 1 - 1 / (2 * (k + 1))`.
4. **Principal Declaration `#245`:**
   `odd_c_valley_excess_sub_unit_peak_drop_and_altitude_expulsion_core`.
-/

namespace PostTaoBridge.OddCValleyExcessAndHighAltitudeExpulsionCore

noncomputable section

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCSubUnitEntropyBootstrapBase
open PostTaoBridge.OddCArchimedeanRemainderBase
open PostTaoBridge.OddCUnconditionalArchimedeanRemainderCore
open PostTaoBridge.OddCSuffixMinRepulsionBase
open PostTaoBridge.OddCSuffixMinRepulsionAndMinBoundCore
open PostTaoBridge.OddCSuffixMinAscRunAndRemainderOscillationCore
open PostTaoBridge.OddCSubUnitSummabilityAndMahlerTailCore

/-! ## 1. Unconditional Odd-`c` Valley-to-Valley Excess Recurrence -/

/-- **Exact Odd-`c` Valley-to-Valley Excess Recurrence (`0` Axioms, All Odd `c ≥ 1, 3 ∤ c`).** -/
theorem odd_c_valley_to_valley_excess_recurrence
    {c : ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {u : ℕ → ℕ} (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) (hinj : Function.Injective u)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c)
    {N h : ℕ} (hh : 1 ≤ h)
    (hasc : ∀ j : ℕ, j < h - 1 → oddCSyrExp hstep (N + j) = 1)
    (hd : 2 ≤ oddCSyrExp hstep (N + (h - 1))) :
    let d := oddCSyrExp hstep (N + (h - 1))
    (2 : ℝ) ^ (h - 1 + d) * (oddCSyrRem c hstep (N + h) - (c : ℝ)) =
      (3 : ℝ) ^ h * (oddCSyrRem c hstep N - (c : ℝ)) -
        (c : ℝ) * (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ d - 2) ∧
    (c : ℝ) * ((2 : ℝ) / 3) ^ h * ((2 : ℝ) ^ (d - 1) - 1) <
      oddCSyrRem c hstep N - (c : ℝ) := by
  intro d
  obtain ⟨hR_gt, _, hE_rec, _, _, _, _, _, _, _, _, _⟩ :=
    odd_c_unconditional_archimedean_3R_minus_c_cascade hc_odd hc3 hodd hinj hstep
  have hclimb : ∀ k : ℕ, k ≤ h - 1 →
      (2 : ℝ) ^ k * (oddCSyrRem c hstep (N + k) - (c : ℝ)) =
        (3 : ℝ) ^ k * (oddCSyrRem c hstep N - (c : ℝ)) := fun k hk => by
    induction k with
    | zero => simp
    | succ k ih =>
        have hk_lt : k < h - 1 := by omega
        have hr := hE_rec (N + k)
        rw [hasc k hk_lt, pow_one] at hr
        have hstep_eq : (2 : ℝ) * (oddCSyrRem c hstep (N + (k + 1)) - (c : ℝ)) =
            3 * (oddCSyrRem c hstep (N + k) - (c : ℝ)) := by
          rw [show N + (k + 1) = N + k + 1 by omega]; linarith
        have ihk := ih (by omega)
        calc (2 : ℝ) ^ (k + 1) * (oddCSyrRem c hstep (N + (k + 1)) - (c : ℝ))
            = (2 : ℝ) ^ k * (2 * (oddCSyrRem c hstep (N + (k + 1)) - (c : ℝ))) := by
                rw [pow_succ]; ring
          _ = (2 : ℝ) ^ k * (3 * (oddCSyrRem c hstep (N + k) - (c : ℝ))) := by rw [hstep_eq]
          _ = 3 * ((2 : ℝ) ^ k * (oddCSyrRem c hstep (N + k) - (c : ℝ))) := by ring
          _ = 3 * ((3 : ℝ) ^ k * (oddCSyrRem c hstep N - (c : ℝ))) := by rw [ihk]
          _ = (3 : ℝ) ^ (k + 1) * (oddCSyrRem c hstep N - (c : ℝ)) := by rw [pow_succ]; ring
  have hc_top := hclimb (h - 1) le_rfl
  have hpk := hE_rec (N + (h - 1))
  have hNh : N + (h - 1) + 1 = N + h := by omega
  rw [hNh] at hpk
  have hval_eq : (2 : ℝ) ^ (h - 1 + d) * (oddCSyrRem c hstep (N + h) - (c : ℝ)) =
      (3 : ℝ) ^ h * (oddCSyrRem c hstep N - (c : ℝ)) -
        (c : ℝ) * (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ d - 2) := by
    have hpow3 : (3 : ℝ) ^ h = 3 * (3 : ℝ) ^ (h - 1) := by
      conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ']
    calc (2 : ℝ) ^ (h - 1 + d) * (oddCSyrRem c hstep (N + h) - (c : ℝ))
        = (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ d * (oddCSyrRem c hstep (N + h) - (c : ℝ))) := by
            rw [pow_add]; ring
      _ = (2 : ℝ) ^ (h - 1) * (3 * (oddCSyrRem c hstep (N + (h - 1)) - (c : ℝ)) -
            (c : ℝ) * ((2 : ℝ) ^ d - 2)) := by rw [hpk]
      _ = 3 * ((2 : ℝ) ^ (h - 1) * (oddCSyrRem c hstep (N + (h - 1)) - (c : ℝ))) -
            (c : ℝ) * (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ d - 2) := by ring
      _ = 3 * ((3 : ℝ) ^ (h - 1) * (oddCSyrRem c hstep N - (c : ℝ))) -
            (c : ℝ) * (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ d - 2) := by rw [hc_top]
      _ = (3 : ℝ) ^ h * (oddCSyrRem c hstep N - (c : ℝ)) -
            (c : ℝ) * (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ d - 2) := by rw [hpow3]; ring
  have hE_pos : 0 < oddCSyrRem c hstep (N + h) - (c : ℝ) := by linarith [hR_gt (N + h)]
  have hlt_main : (c : ℝ) * (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ d - 2) <
      (3 : ℝ) ^ h * (oddCSyrRem c hstep N - (c : ℝ)) := by
    have : 0 < (2 : ℝ) ^ (h - 1 + d) * (oddCSyrRem c hstep (N + h) - (c : ℝ)) := by positivity
    linarith
  have h2_d : (2 : ℝ) ^ d - 2 = 2 * ((2 : ℝ) ^ (d - 1) - 1) := by
    have : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    linarith
  have h2_h : (2 : ℝ) ^ h = 2 * (2 : ℝ) ^ (h - 1) := by
    conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ']
  have hceil : (c : ℝ) * ((2 : ℝ) / 3) ^ h * ((2 : ℝ) ^ (d - 1) - 1) <
      oddCSyrRem c hstep N - (c : ℝ) := by
    rw [div_pow]
    have h3h_pos : (0 : ℝ) < (3 : ℝ) ^ h := by positivity
    rw [show (c : ℝ) * ((2 : ℝ) ^ h / (3 : ℝ) ^ h) * ((2 : ℝ) ^ (d - 1) - 1) =
        ((c : ℝ) * (2 : ℝ) ^ h * ((2 : ℝ) ^ (d - 1) - 1)) / (3 : ℝ) ^ h by ring]
    rw [div_lt_iff₀ h3h_pos]
    calc (c : ℝ) * (2 : ℝ) ^ h * ((2 : ℝ) ^ (d - 1) - 1)
        = (c : ℝ) * (2 : ℝ) ^ (h - 1) * (2 * ((2 : ℝ) ^ (d - 1) - 1)) := by rw [h2_h]; ring
      _ = (c : ℝ) * (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ d - 2) := by rw [h2_d]
      _ < (3 : ℝ) ^ h * (oddCSyrRem c hstep N - (c : ℝ)) := hlt_main
      _ = (oddCSyrRem c hstep N - (c : ℝ)) * (3 : ℝ) ^ h := by ring
  exact ⟨hval_eq, hceil⟩

/-! ## 2. Unconditional Sub-Unit Peak-Drop Ceiling & Global Weighted Peak-Drop Series -/

/-- **Unconditional Sub-Unit `o(u_N^{19/20})` Peak-Drop Ceiling & Global Peak-Drop Series (`0` Axioms).** -/
theorem odd_c_sub_unit_peak_drop_ceiling_and_series
    {c : ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {u : ℕ → ℕ} (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) (hinj : Function.Injective u)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) :
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∀ M : ℕ, N ≤ M → u N ≤ u M) →
      (2 : ℝ) ^ oddCSyrExp hstep N ≤ ε * (u N : ℝ) ^ (19 / 20 : ℝ) + 2 ∧
      ∀ h : ℕ, 1 ≤ h →
        (∀ j : ℕ, j < h - 1 → oddCSyrExp hstep (N + j) = 1) →
        2 ≤ oddCSyrExp hstep (N + (h - 1)) →
        ((2 : ℝ) / 3) ^ h * ((2 : ℝ) ^ (oddCSyrExp hstep (N + (h - 1)) - 1) - 1) ≤
          ε * (u N : ℝ) ^ (19 / 20 : ℝ)) ∧
    (Summable (fun t : ℕ => ((2 : ℝ) ^ oddCSyrExp hstep t - 2) / ((u t : ℝ) + (c : ℝ))) ∧
     ∀ M : ℕ, ∑ t ∈ Finset.range M,
        ((2 : ℝ) ^ oddCSyrExp hstep t - 2) / ((u t : ℝ) + (c : ℝ)) ≤
       3 * oddCSyrAlpha c hstep / ((c : ℝ) * ((u 0 : ℝ) + (c : ℝ)))) := by
  have hc_p : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  have h19 := binaryEntropyC_log3_two_lt_nineteen_twentieths
  obtain ⟨_, _, hmah⟩ :=
    unconditional_odd_c_suffix_min_power_tail_and_mahler_excess hc_pos hc_odd hc3 h19 (by norm_num)
  obtain ⟨_, _, ho⟩ := hmah hodd hinj hstep
  obtain ⟨hR_gt, _, hE_rec, _, _, _, _, _, _, _, _, _⟩ :=
    odd_c_unconditional_archimedean_3R_minus_c_cascade hc_odd hc3 hodd hinj hstep
  have hceil : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∀ M : ℕ, N ≤ M → u N ≤ u M) →
      (2 : ℝ) ^ oddCSyrExp hstep N ≤ ε * (u N : ℝ) ^ (19 / 20 : ℝ) + 2 ∧
      ∀ h : ℕ, 1 ≤ h →
        (∀ j : ℕ, j < h - 1 → oddCSyrExp hstep (N + j) = 1) →
        2 ≤ oddCSyrExp hstep (N + (h - 1)) →
        ((2 : ℝ) / 3) ^ h * ((2 : ℝ) ^ (oddCSyrExp hstep (N + (h - 1)) - 1) - 1) ≤
          ε * (u N : ℝ) ^ (19 / 20 : ℝ) := fun ε hε => by
    obtain ⟨N₀, hN₀⟩ := ho ((c : ℝ) * ε / 3) (by positivity)
    refine ⟨N₀, fun N hN hmin => ?_⟩
    have huN_pos : (0 : ℝ) < (u N : ℝ) := by exact_mod_cast (hodd N).1
    have hrem_bd := hN₀ N hN hmin
    have hpow_id : (u N : ℝ) * (u N : ℝ) ^ (-(1 - (19 / 20 : ℝ))) = (u N : ℝ) ^ (19 / 20 : ℝ) := by
      calc (u N : ℝ) * (u N : ℝ) ^ (-(1 - (19 / 20 : ℝ)))
          = (u N : ℝ) ^ (1 : ℝ) * (u N : ℝ) ^ (-(1 - (19 / 20 : ℝ))) := by rw [Real.rpow_one]
        _ = (u N : ℝ) ^ ((1 : ℝ) + -(1 - (19 / 20 : ℝ))) := (Real.rpow_add huN_pos _ _).symm
        _ = (u N : ℝ) ^ (19 / 20 : ℝ) := by norm_num
    have hE_le : oddCSyrRem c hstep N - (c : ℝ) ≤
        ((c : ℝ) * ε / 3) * (u N : ℝ) ^ (19 / 20 : ℝ) := by
      have hm := (div_le_iff₀ huN_pos).mp hrem_bd
      have hrew : (c : ℝ) * ε / 3 * (u N : ℝ) ^ (-(1 - (19 / 20 : ℝ))) * (u N : ℝ) =
          (c : ℝ) * ε / 3 * ((u N : ℝ) * (u N : ℝ) ^ (-(1 - (19 / 20 : ℝ)))) := by ring
      rw [hrew, hpow_id] at hm
      linarith
    have h1 : (2 : ℝ) ^ oddCSyrExp hstep N ≤ ε * (u N : ℝ) ^ (19 / 20 : ℝ) + 2 := by
      have hE_nxt : 0 < oddCSyrRem c hstep (N + 1) - (c : ℝ) := by linarith [hR_gt (N + 1)]
      have hrec := hE_rec N
      have hlt : (c : ℝ) * ((2 : ℝ) ^ oddCSyrExp hstep N - 2) <
          3 * (oddCSyrRem c hstep N - (c : ℝ)) := by
        have : 0 < (2 : ℝ) ^ oddCSyrExp hstep N * (oddCSyrRem c hstep (N + 1) - (c : ℝ)) := by positivity
        linarith
      have hle_c : (c : ℝ) * ((2 : ℝ) ^ oddCSyrExp hstep N - 2) ≤
          (c : ℝ) * (ε * (u N : ℝ) ^ (19 / 20 : ℝ)) := by linarith
      have := le_of_mul_le_mul_left hle_c hc_p
      linarith
    have h2 : ∀ h : ℕ, 1 ≤ h →
        (∀ j : ℕ, j < h - 1 → oddCSyrExp hstep (N + j) = 1) →
        2 ≤ oddCSyrExp hstep (N + (h - 1)) →
        ((2 : ℝ) / 3) ^ h * ((2 : ℝ) ^ (oddCSyrExp hstep (N + (h - 1)) - 1) - 1) ≤
          ε * (u N : ℝ) ^ (19 / 20 : ℝ) := fun h hh hasc hd => by
      have hvr := (odd_c_valley_to_valley_excess_recurrence hc_pos hc_odd hc3 hodd hinj hstep hh hasc hd).2
      have hle_c : (c : ℝ) * (((2 : ℝ) / 3) ^ h * ((2 : ℝ) ^ (oddCSyrExp hstep (N + (h - 1)) - 1) - 1)) ≤
          (c : ℝ) * (ε * (u N : ℝ) ^ (19 / 20 : ℝ)) := by
        have hpos_ep : (0 : ℝ) < (u N : ℝ) ^ (19 / 20 : ℝ) := by positivity
        have h1 : (c : ℝ) * (((2 : ℝ) / 3) ^ h * ((2 : ℝ) ^ (oddCSyrExp hstep (N + (h - 1)) - 1) - 1)) <
            oddCSyrRem c hstep N - (c : ℝ) := by linarith [hvr]
        have h2 : ((c : ℝ) * ε / 3) * (u N : ℝ) ^ (19 / 20 : ℝ) ≤
            (c : ℝ) * (ε * (u N : ℝ) ^ (19 / 20 : ℝ)) := by
          have hpos_all : 0 < (c : ℝ) * (ε * (u N : ℝ) ^ (19 / 20 : ℝ)) := by positivity
          linarith
        linarith
      exact le_of_mul_le_mul_left hle_c hc_p
    exact ⟨h1, h2⟩
  -- Global weighted peak-drop series via direct telescoping of B_t = 2^{S_t} (u_t + c) / 3^t
  let B : ℕ → ℝ := fun t => (2 : ℝ) ^ oddCSyrSum hstep t * ((u t : ℝ) + (c : ℝ)) / (3 : ℝ) ^ t
  have hB_pos : ∀ t : ℕ, 0 < B t := fun t => by
    dsimp [B]
    have h1 : (0 : ℝ) < (u t : ℝ) := by exact_mod_cast (hodd t).1
    have h2 : (0 : ℝ) < (u t : ℝ) + (c : ℝ) := by linarith
    positivity
  have hB_diff : ∀ t : ℕ, B (t + 1) - B t =
      ((c : ℝ) / 3) * (B t * (((2 : ℝ) ^ oddCSyrExp hstep t - 2) / ((u t : ℝ) + (c : ℝ)))) := fun t => by
    have hst : (2 : ℝ) ^ oddCSyrExp hstep t * (u (t + 1) : ℝ) = 3 * (u t : ℝ) + (c : ℝ) := by
      exact_mod_cast (oddCSyrExp_spec hstep t).2
    have huc_ne : (u t : ℝ) + (c : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (u t : ℝ) := by exact_mod_cast (hodd t).1
      linarith
    have h3t_ne : (3 : ℝ) ^ t ≠ 0 := by positivity
    dsimp [B]
    rw [show oddCSyrSum hstep (t + 1) = oddCSyrSum hstep t + oddCSyrExp hstep t by
          unfold oddCSyrSum; exact Finset.sum_range_succ _ t,
        pow_add, pow_succ']
    have hmul : (2 : ℝ) ^ oddCSyrSum hstep t * (2 : ℝ) ^ oddCSyrExp hstep t * ((u (t + 1) : ℝ) + (c : ℝ)) =
        (2 : ℝ) ^ oddCSyrSum hstep t * (3 * (u t : ℝ) + (c : ℝ) + (2 : ℝ) ^ oddCSyrExp hstep t * (c : ℝ)) := by
      linear_combination (2 : ℝ) ^ oddCSyrSum hstep t * hst
    rw [hmul]
    field_simp [huc_ne, h3t_ne]
    ring
  have hB_ge_B0 : ∀ t : ℕ, B 0 ≤ B t := fun t => by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
        have hnn : 0 ≤ ((2 : ℝ) ^ oddCSyrExp hstep t - 2) / ((u t : ℝ) + (c : ℝ)) := by
          have ha1 : (2 : ℝ) ≤ (2 : ℝ) ^ oddCSyrExp hstep t := by
            calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
              _ ≤ _ := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (oddCSyrExp_spec hstep t).1
          exact div_nonneg (by linarith) (by positivity)
        have hdn : 0 ≤ B (t + 1) - B t := by rw [hB_diff t]; exact mul_nonneg (by positivity) (mul_nonneg (hB_pos t).le hnn)
        linarith
  have hB_le_alpha : ∀ t : ℕ, B t ≤ oddCSyrAlpha c hstep := fun t => by
    have hR := hR_gt t
    unfold oddCSyrRem at hR
    have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ oddCSyrSum hstep t := by positivity
    have h3t_pos : (0 : ℝ) < (3 : ℝ) ^ t := by positivity
    have h1 : ((u t : ℝ) + (c : ℝ)) < oddCSyrAlpha c hstep * ((3 : ℝ) ^ t / (2 : ℝ) ^ oddCSyrSum hstep t) := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 (div_pos h2S_pos h3t_pos)
    have hrhs : (2 : ℝ) ^ oddCSyrSum hstep t / (3 : ℝ) ^ t *
        (oddCSyrAlpha c hstep * ((3 : ℝ) ^ t / (2 : ℝ) ^ oddCSyrSum hstep t)) = oddCSyrAlpha c hstep := by
      field_simp [h2S_pos.ne', h3t_pos.ne']
    rw [hrhs] at h2
    exact (show B t = (2 : ℝ) ^ oddCSyrSum hstep t / (3 : ℝ) ^ t * ((u t : ℝ) + (c : ℝ)) by
      dsimp [B]; ring).trans_le h2.le
  have hw_nn : ∀ t : ℕ, 0 ≤ ((2 : ℝ) ^ oddCSyrExp hstep t - 2) / ((u t : ℝ) + (c : ℝ)) := fun t => by
    have ha1 : (2 : ℝ) ≤ (2 : ℝ) ^ oddCSyrExp hstep t := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ _ := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (oddCSyrExp_spec hstep t).1
    exact div_nonneg (by linarith) (by positivity)
  have hpart : ∀ M : ℕ, ∑ t ∈ Finset.range M,
      ((2 : ℝ) ^ oddCSyrExp hstep t - 2) / ((u t : ℝ) + (c : ℝ)) ≤
      3 * oddCSyrAlpha c hstep / ((c : ℝ) * ((u 0 : ℝ) + (c : ℝ))) := fun M => by
    have hB0_pos : 0 < B 0 := hB_pos 0
    have hterm : ∀ t : ℕ, ((2 : ℝ) ^ oddCSyrExp hstep t - 2) / ((u t : ℝ) + (c : ℝ)) ≤
        (3 / ((c : ℝ) * B 0)) * (B (t + 1) - B t) := fun t => by
      rw [hB_diff t]
      have hge : B 0 ≤ B t := hB_ge_B0 t
      have h1 : (3 / ((c : ℝ) * B 0)) * (((c : ℝ) / 3) * (B t * (((2 : ℝ) ^ oddCSyrExp hstep t - 2) / ((u t : ℝ) + (c : ℝ))))) =
          (B t / B 0) * (((2 : ℝ) ^ oddCSyrExp hstep t - 2) / ((u t : ℝ) + (c : ℝ))) := by
        field_simp [hc_p.ne', hB0_pos.ne']
      rw [h1]
      exact le_mul_of_one_le_left (hw_nn t) ((one_le_div hB0_pos).mpr hge)
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range M) => hterm t
    rw [← Finset.mul_sum] at hsum
    have htel : ∑ t ∈ Finset.range M, (B (t + 1) - B t) = B M - B 0 := Finset.sum_range_sub B M
    rw [htel] at hsum
    have hB0_eq : B 0 = (u 0 : ℝ) + (c : ℝ) := by simp [B, oddCSyrSum]
    have hBM_le : B M - B 0 ≤ oddCSyrAlpha c hstep := by linarith [hB_le_alpha M]
    exact hsum.trans (by
      rw [hB0_eq]
      have hsc := mul_le_mul_of_nonneg_left hBM_le (by positivity : (0 : ℝ) ≤ 3 / ((c : ℝ) * ((u 0 : ℝ) + (c : ℝ))))
      rw [hB0_eq] at hsc
      exact hsc.trans_eq (by rw [div_mul_eq_mul_div]))
  exact ⟨hceil, summable_of_sum_range_le hw_nn hpart, hpart⟩

/-! ## 3. Universal `(M, η)` Arbitrary-Altitude Cycle Expulsion Dichotomy -/

/-- **Universal `(M, η)` Odd-`c` Arbitrary-Altitude Cycle Expulsion Dichotomy (`0` Axioms):**
Generalises `#244`'s fixed `(M = 35, η = 3/4)` `Seam2A` floor to every altitude multiplier `M ≥ 1`
and every `η ∈ (0, 1)`, covering `#543`'s parametric `k`-checkpoint regime `η = 1 - 1/(2(k+1))`. -/
theorem odd_c_cycle_arbitrary_altitude_expulsion_dichotomy
    {c : ℕ} (hc_odd : c % 2 = 1) :
    ∃ C19 : ℝ, 0 < C19 ∧
      ∀ (W : OddCShortcutCycle c) {M η : ℝ}, 1 ≤ M → 0 < η → η < 1 →
        let E_in := (Finset.range W.period).filter (fun t =>
          ((collatzShortcutC c)^[t] W.x_min : ℝ) ≤ M * (W.x_min : ℝ))
        let E_out := (Finset.range W.period).filter (fun t =>
          M * (W.x_min : ℝ) < ((collatzShortcutC c)^[t] W.x_min : ℝ))
        (E_in.card : ℝ) ≤ C19 * (M * (W.x_min : ℝ)) ^ (19 / 20 : ℝ) ∧
        (((η / C19) ^ (20 / 19 : ℝ) / M) * (W.period : ℝ) ^ (20 / 19 : ℝ) ≤ (W.x_min : ℝ) ∨
          (1 - η) * (W.period : ℝ) < (E_out.card : ℝ)) := by
  have h19 := binaryEntropyC_log3_two_lt_nineteen_twentieths
  obtain ⟨C19, hC19_pos, hcyc⟩ := odd_c_cycle_rpow_sum_and_seam2a_floor hc_odd h19 (by norm_num)
  refine ⟨C19, hC19_pos, fun W {M η} hM hη0 hη1 => ?_⟩
  intro E_in E_out
  have hx_pos : (0 : ℝ) < (W.x_min : ℝ) := by exact_mod_cast W.hx_pos
  have hsum_le : ∑ t ∈ Finset.range W.period,
      (1 : ℝ) / ((collatzShortcutC c)^[t] W.x_min : ℝ) ^ (19 / 20 : ℝ) ≤ C19 := (hcyc W).1
  have hEin_sum : (E_in.card : ℝ) / (M * (W.x_min : ℝ)) ^ (19 / 20 : ℝ) ≤ C19 :=
    calc (E_in.card : ℝ) / (M * (W.x_min : ℝ)) ^ (19 / 20 : ℝ)
        = ∑ _t ∈ E_in, (1 : ℝ) / (M * (W.x_min : ℝ)) ^ (19 / 20 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ t ∈ E_in, (1 : ℝ) / ((collatzShortcutC c)^[t] W.x_min : ℝ) ^ (19 / 20 : ℝ) :=
            Finset.sum_le_sum fun t ht =>
              one_div_le_one_div_of_le
                (Real.rpow_pos_of_pos (by exact_mod_cast collatzShortcutC_iterate_pos c t W.hx_pos) _)
                (Real.rpow_le_rpow (Nat.cast_nonneg _) (Finset.mem_filter.mp ht).2 (by norm_num))
      _ ≤ ∑ t ∈ Finset.range W.period,
            (1 : ℝ) / ((collatzShortcutC c)^[t] W.x_min : ℝ) ^ (19 / 20 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ C19 := hsum_le
  have hEin_cap : (E_in.card : ℝ) ≤ C19 * (M * (W.x_min : ℝ)) ^ (19 / 20 : ℝ) :=
    (div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mp hEin_sum
  refine ⟨hEin_cap, ?_⟩
  by_cases hhigh : (1 - η) * (W.period : ℝ) < (E_out.card : ℝ)
  · exact Or.inr hhigh
  · left
    push Not at hhigh
    have hpart : E_out.card + E_in.card = W.period := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.range W.period)
        (p := fun t => M * (W.x_min : ℝ) < ((collatzShortcutC c)^[t] W.x_min : ℝ))
      simpa only [E_out, E_in, not_lt, Finset.card_range] using this
    have hpartR : (E_out.card : ℝ) + (E_in.card : ℝ) = (W.period : ℝ) := by exact_mod_cast hpart
    have hEin_ge : η * (W.period : ℝ) ≤ (E_in.card : ℝ) := by linarith
    have hle1 : (η / C19) * (W.period : ℝ) ≤ (M * (W.x_min : ℝ)) ^ (19 / 20 : ℝ) := by
      have h1 : η * (W.period : ℝ) ≤ C19 * (M * (W.x_min : ℝ)) ^ (19 / 20 : ℝ) := hEin_ge.trans hEin_cap
      rw [div_mul_eq_mul_div, div_le_iff₀ hC19_pos]; linarith
    have hpow := Real.rpow_le_rpow (by positivity) hle1 (by norm_num : (0 : ℝ) ≤ 20 / 19)
    rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ M * (W.x_min : ℝ))] at hpow
    norm_num at hpow
    have hM_pos : 0 < M := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]; linarith

/-! ## 4. Principal Declaration `#245` -/

/-- **Principal Declaration `#245` (`odd_c_valley_excess_sub_unit_peak_drop_and_altitude_expulsion_core`):**
Bundles unconditional (`0` axioms; `collatz_conjecture_closed = false`) Wall-2 odd-`c`
valley-to-valley excess recurrence, sub-unit `o(u_N^{19/20})` peak-drop ceiling, global weighted
peak-drop series convergence, and universal `(M, η)` arbitrary-altitude cycle expulsion dichotomy. -/
theorem odd_c_valley_excess_sub_unit_peak_drop_and_altitude_expulsion_core
    {c : ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    (∀ {u : ℕ → ℕ}, (∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) → Function.Injective u →
      ∀ (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c),
      (∀ {N h : ℕ}, 1 ≤ h →
        (∀ j : ℕ, j < h - 1 → oddCSyrExp hstep (N + j) = 1) →
        2 ≤ oddCSyrExp hstep (N + (h - 1)) →
        let d := oddCSyrExp hstep (N + (h - 1))
        (2 : ℝ) ^ (h - 1 + d) * (oddCSyrRem c hstep (N + h) - (c : ℝ)) =
          (3 : ℝ) ^ h * (oddCSyrRem c hstep N - (c : ℝ)) -
            (c : ℝ) * (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ d - 2) ∧
        (c : ℝ) * ((2 : ℝ) / 3) ^ h * ((2 : ℝ) ^ (d - 1) - 1) <
          oddCSyrRem c hstep N - (c : ℝ)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        (∀ M : ℕ, N ≤ M → u N ≤ u M) →
        (2 : ℝ) ^ oddCSyrExp hstep N ≤ ε * (u N : ℝ) ^ (19 / 20 : ℝ) + 2 ∧
        ∀ h : ℕ, 1 ≤ h →
          (∀ j : ℕ, j < h - 1 → oddCSyrExp hstep (N + j) = 1) →
          2 ≤ oddCSyrExp hstep (N + (h - 1)) →
          ((2 : ℝ) / 3) ^ h * ((2 : ℝ) ^ (oddCSyrExp hstep (N + (h - 1)) - 1) - 1) ≤
            ε * (u N : ℝ) ^ (19 / 20 : ℝ)) ∧
      (Summable (fun t : ℕ => ((2 : ℝ) ^ oddCSyrExp hstep t - 2) / ((u t : ℝ) + (c : ℝ))) ∧
       ∀ M : ℕ, ∑ t ∈ Finset.range M,
          ((2 : ℝ) ^ oddCSyrExp hstep t - 2) / ((u t : ℝ) + (c : ℝ)) ≤
         3 * oddCSyrAlpha c hstep / ((c : ℝ) * ((u 0 : ℝ) + (c : ℝ))))) ∧
    (∃ C19 : ℝ, 0 < C19 ∧
      ∀ (W : OddCShortcutCycle c) {M η : ℝ}, 1 ≤ M → 0 < η → η < 1 →
        let E_in := (Finset.range W.period).filter (fun t =>
          ((collatzShortcutC c)^[t] W.x_min : ℝ) ≤ M * (W.x_min : ℝ))
        let E_out := (Finset.range W.period).filter (fun t =>
          M * (W.x_min : ℝ) < ((collatzShortcutC c)^[t] W.x_min : ℝ))
        (E_in.card : ℝ) ≤ C19 * (M * (W.x_min : ℝ)) ^ (19 / 20 : ℝ) ∧
        (((η / C19) ^ (20 / 19 : ℝ) / M) * (W.period : ℝ) ^ (20 / 19 : ℝ) ≤ (W.x_min : ℝ) ∨
          (1 - η) * (W.period : ℝ) < (E_out.card : ℝ))) :=
  ⟨fun hodd hinj hstep =>
    ⟨fun hh hasc hd => odd_c_valley_to_valley_excess_recurrence hc_pos hc_odd hc3 hodd hinj hstep hh hasc hd,
     odd_c_sub_unit_peak_drop_ceiling_and_series hc_pos hc_odd hc3 hodd hinj hstep⟩,
   odd_c_cycle_arbitrary_altitude_expulsion_dichotomy hc_odd⟩

end

end PostTaoBridge.OddCValleyExcessAndHighAltitudeExpulsionCore

/- APAF Bioinformatics | OddCValleyExcessAndHighAltitudeExpulsionCore.lean | Approved | 2026-12-24 -/
