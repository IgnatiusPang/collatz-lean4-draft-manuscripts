/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AperiodicReductionAndArbitraryKTelescopingCore
import CollatzAnalytic.ThreeBlockBohrZeroWrapLiftingAndLinearZeroRunCore

/-!
# Multi-Run Adelic Product, Super-Logarithmic Subspace Ceiling, Past-Future MITM Lock, & Aperiodic Local-Time (`#597`)

Establishes four unconditional (`0`-premise, `∀`) `Side A` structural theorems and conditional
Subspace-to-zero-run bridges building directly on `#584`, `#594`, and `#596`:

1. **Odd-Mersenne Reflection & Exact `(2d + 1)`-Dimensional `S`-Adic Product (`Pillar 1`):**
   - `odd_mersenne_spike_forces_unit_drop_and_unit_next_run`: for `q_j = 1, c = 1` and odd `u ≥ 1`,
     `r = 1 ∧ u₁ = 1`, breaking `#584`'s extremal consecutive Mersenne spike assumption.
   - `multirun_d_step_elimination_and_exact_s_adic_product`: exact `d`-step run-pair elimination
     `2^{T_d} q_d - 3^{U_d} q_0 = c * D_d` and exact `(2d + 1)`-coordinate `S`-adic product
     cancellation `(|c|^{2d} * |q_0|) / 2^{T_d}` (`Foil 1d`-coupled via `|c|^{2d}`).
2. **Fixed-`d` Subspace-to-Altitude Bridges Breaking `#584`'s `O(log L)` Ceiling (`Pillar 2`):**
   - `n3_subspace_cuts_altitude_growth_base`: cuts `#584`'s geometric growth base strictly from
     `log 3 / log 2 ≈ 1.58496` below `1.34` (specifically `γ = (β ε + √((β ε)^2 + 4 α)) / 2 < 1.34`
     for `0 ≤ ε ≤ 1 / 100`).
   - `fixed_d_subspace_forces_superlogarithmic_zero_runs`: any fixed-`d` Subspace linear bound
     forcing `A ((m + 1) * d) ≤ 2 * A (m * d) + C_d` and `S ((m + 1) * d) ≤ S (m * d) + 2 * A (m * d) + C_d`
     implies `k(L) / log L → ∞` (`∀ K > 0, ∃ L₀, ...`).
3. **Exact `x₀`-Free Past-Future Meet-in-the-Middle Integer Lock (`Pillar 3`):**
   - `interior_split_past_3adic_eq_future_2adic_state`: proves past `3`-adic and future `2`-adic
     congruences and exact integer equality `r₃ = x_t = r₂` whenever `0 ≤ x_t < min(3^{m₁}, 2^{L-t})`,
     plus explicit sufficient inequalities inside `#594`'s coupled `x₀ + c ≤ B` polynomial tube.
4. **Exact `#596` Aperiodic Disjoint Orbit Partition, Linear Balance, & Local-Time Law (`Pillar 4`):**
   - `aperiodic_orbit_disjoint_image_partition_and_level_crossing`: disjoint partition
     `2(A \ {x₀}) = (3 A_odd' + 1) ⊔ A_even'`, exact linear balance
     `∑_{odd} x_t - ∑_{even} x_t = 2 x_L - 2 x_0 - m_L`, and exact level-crossing local-time law.

Scientific scope: `Side A` unconditional structural framing and Subspace-to-zero-run bridges;
explicitly **NOT** a closure of the open Regime-B aperiodic bulk (`DE-0247`--`DE-0253`).

Principal Declaration (`#597`):
- `multirun_adelic_subspace_ceiling_and_mitm_core`
-/

namespace CollatzAnalytic.MultiRunAdelicProductSubspaceCeilingAndMitmCore

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.UnifiedBallotConeCollatzReductionCore
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.SupercriticalSubhorizonGhostEvacuationAndOffsetDominanceCore
open CollatzAnalytic.PositiveOffsetCycleExitAndFoil1dBase

/-! ## 1. Odd-Mersenne Reflection & Exact `(2d + 1)`-Dimensional `S`-Adic Product -/

private lemma three_pow_odd_mod_eight {u : ℕ} (hu : Odd u) :
    (3 : ℤ) ^ u % 8 = 3 := by
  rcases hu with ⟨k, rfl⟩
  induction k with
  | zero => norm_num
  | succ k ih =>
      have hrew : (3 : ℤ) ^ (2 * (k + 1) + 1) = 9 * (3 : ℤ) ^ (2 * k + 1) := by
        have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
        rw [this, pow_add]; ring
      rw [hrew, Int.mul_emod, ih]
      norm_num

/-- **Pillar 1a (Unconditional Odd-Mersenne Reflection):** For `q_j = 1, c = 1` and odd `u ≥ 1`,
`v₂(3^u - 1) = 1` and `v₂(3^u + 1) = 2`, forcing `r = 1 ∧ u₁ = 1` identically. -/
theorem odd_mersenne_spike_forces_unit_drop_and_unit_next_run
    {u r u₁ : ℕ} {q₁ : ℤ}
    (hu_odd : Odd u) (hr : 1 ≤ r) (hu₁ : 1 ≤ u₁)
    (hr_dvd : (2 : ℤ) ^ r ∣ (3 : ℤ) ^ u - 1)
    (hrec : (2 : ℤ) ^ (r + u₁) * q₁ - (3 : ℤ) ^ u = (2 : ℤ) ^ r - 1) :
    r = 1 ∧ u₁ = 1 := by
  have hmod8 : (3 : ℤ) ^ u % 8 = 3 := three_pow_odd_mod_eight hu_odd
  have hr_eq : r = 1 := by
    by_contra hne
    have hr2 : 2 ≤ r := by omega
    have h4 : (4 : ℤ) ∣ (3 : ℤ) ^ u - 1 :=
      dvd_trans (by
        have h : (2 : ℤ) ^ 2 ∣ (2 : ℤ) ^ r := pow_dvd_pow 2 hr2
        simpa using h) hr_dvd
    rcases h4 with ⟨t, ht⟩
    omega
  refine ⟨hr_eq, ?_⟩
  subst hr_eq
  by_contra hne1
  have hu2 : 2 ≤ u₁ := by omega
  have hsum : (2 : ℤ) ^ (1 + u₁) * q₁ = (3 : ℤ) ^ u + 1 := by linarith
  have h8 : (8 : ℤ) ∣ (3 : ℤ) ^ u + 1 := by
    rw [← hsum]
    refine dvd_mul_of_dvd_left ?_ q₁
    have h : (2 : ℤ) ^ 3 ∣ (2 : ℤ) ^ (1 + u₁) := pow_dvd_pow 2 (by omega)
    simpa using h
  rcases h8 with ⟨t, ht⟩
  omega

/-- **Pillar 1b (Exact `d`-Step Run-Pair Elimination & `(2d + 1)`-Term `S`-Adic Product):**
Eliminating `d` run-pairs gives `2^{T_d} q_d - 3^{U_d} q_0 = c * D_d`, and the exact product over
`S = {∞, 2, 3}` of all `2d + 1` coordinates times `|2^{T_d} q_d|_2 = 2^{-T_d}` equals
`(|c|^{2d} * |q_0|) / 2^{T_d}`. -/
theorem multirun_d_step_elimination_and_exact_s_adic_product
    {d : ℕ} {c : ℤ} {u r : ℕ → ℕ} {q : ℕ → ℤ}
    (hrec : ∀ i : ℕ, i < d →
      (2 : ℤ) ^ (r i + u (i + 1)) * q (i + 1) - (3 : ℤ) ^ (u i) * q i =
        c * ((2 : ℤ) ^ (r i) - 1)) :
    let U : ℕ → ℕ := fun m => ∑ i ∈ Finset.range m, u i
    let T : ℕ → ℕ := fun m => ∑ i ∈ Finset.range m, (r i + u (i + 1))
    (2 : ℤ) ^ T d * q d - (3 : ℤ) ^ U d * q 0 =
        c * ∑ i ∈ Finset.range d,
          (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ T i * ((2 : ℤ) ^ (r i) - 1) ∧
      ((2 : ℝ) ^ T d)⁻¹ *
          (|(3 : ℝ) ^ U d * (q 0 : ℝ)| * (3 : ℝ) ^ (-(U d : ℤ))) *
          (∏ i ∈ Finset.range d,
            (|(c : ℝ) * (3 : ℝ) ^ (U d - U (i + 1)) * (2 : ℝ) ^ (T i + r i)| *
              (2 : ℝ) ^ (-((T i + r i : ℕ) : ℤ)) *
              (3 : ℝ) ^ (-((U d - U (i + 1) : ℕ) : ℤ))) *
            (|-(c : ℝ) * (3 : ℝ) ^ (U d - U (i + 1)) * (2 : ℝ) ^ T i| *
              (2 : ℝ) ^ (-((T i : ℕ) : ℤ)) *
              (3 : ℝ) ^ (-((U d - U (i + 1) : ℕ) : ℤ)))) =
        (|(c : ℝ)| ^ (2 * d) * |(q 0 : ℝ)|) / (2 : ℝ) ^ T d := by
  intro U T
  have helim : (2 : ℤ) ^ T d * q d - (3 : ℤ) ^ U d * q 0 =
      c * ∑ i ∈ Finset.range d,
        (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ T i * ((2 : ℤ) ^ (r i) - 1) := by
    induction d with
    | zero =>
        simp [U, T]
    | succ d ih =>
        have ihd := ih (fun i hi => hrec i (by omega))
        have hlast := hrec d (by omega)
        have hU_succ : U (d + 1) = U d + u d := by simp [U, Finset.sum_range_succ]
        have hT_succ : T (d + 1) = T d + (r d + u (d + 1)) := by simp [T, Finset.sum_range_succ]
        have hsum_step :
            (∑ i ∈ Finset.range (d + 1),
              (3 : ℤ) ^ (U (d + 1) - U (i + 1)) * (2 : ℤ) ^ T i * ((2 : ℤ) ^ (r i) - 1)) =
            (3 : ℤ) ^ (u d) * (∑ i ∈ Finset.range d,
              (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ T i * ((2 : ℤ) ^ (r i) - 1)) +
              (2 : ℤ) ^ T d * ((2 : ℤ) ^ (r d) - 1) := by
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          have hle : U (i + 1) ≤ U d := Finset.sum_le_sum_of_subset (Finset.range_mono (by
            have := Finset.mem_range.mp hi; omega))
          have hexp : U (d + 1) - U (i + 1) = u d + (U d - U (i + 1)) := by omega
          rw [hexp, pow_add]; ring
        rw [hsum_step, hT_succ, hU_succ, pow_add, pow_add]
        have h1 : (2 : ℤ) ^ T d * ((2 : ℤ) ^ r d * (2 : ℤ) ^ u (d + 1)) * q (d + 1) =
            (3 : ℤ) ^ u d * ((2 : ℤ) ^ T d * q d) +
              c * ((2 : ℤ) ^ T d * ((2 : ℤ) ^ r d - 1)) := by
          have := congrArg (fun z : ℤ => (2 : ℤ) ^ T d * z) hlast
          rw [pow_add] at this
          linear_combination this
        have h2 := congrArg (fun z : ℤ => (3 : ℤ) ^ u d * z) ihd
        linear_combination h1 + h2
  have hprod :
      ((2 : ℝ) ^ T d)⁻¹ *
          (|(3 : ℝ) ^ U d * (q 0 : ℝ)| * (3 : ℝ) ^ (-(U d : ℤ))) *
          (∏ i ∈ Finset.range d,
            (|(c : ℝ) * (3 : ℝ) ^ (U d - U (i + 1)) * (2 : ℝ) ^ (T i + r i)| *
              (2 : ℝ) ^ (-((T i + r i : ℕ) : ℤ)) *
              (3 : ℝ) ^ (-((U d - U (i + 1) : ℕ) : ℤ))) *
            (|-(c : ℝ) * (3 : ℝ) ^ (U d - U (i + 1)) * (2 : ℝ) ^ T i| *
              (2 : ℝ) ^ (-((T i : ℕ) : ℤ)) *
              (3 : ℝ) ^ (-((U d - U (i + 1) : ℕ) : ℤ)))) =
        (|(c : ℝ)| ^ (2 * d) * |(q 0 : ℝ)|) / (2 : ℝ) ^ T d := by
    have hq0_term : |(3 : ℝ) ^ U d * (q 0 : ℝ)| * (3 : ℝ) ^ (-(U d : ℤ)) = |(q 0 : ℝ)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ U d), zpow_neg, zpow_natCast]
      have hne : (3 : ℝ) ^ U d ≠ 0 := by positivity
      field_simp [hne]
    have hfac : ∀ i ∈ Finset.range d,
        (|(c : ℝ) * (3 : ℝ) ^ (U d - U (i + 1)) * (2 : ℝ) ^ (T i + r i)| *
          (2 : ℝ) ^ (-((T i + r i : ℕ) : ℤ)) *
          (3 : ℝ) ^ (-((U d - U (i + 1) : ℕ) : ℤ))) *
        (|-(c : ℝ) * (3 : ℝ) ^ (U d - U (i + 1)) * (2 : ℝ) ^ T i| *
          (2 : ℝ) ^ (-((T i : ℕ) : ℤ)) *
          (3 : ℝ) ^ (-((U d - U (i + 1) : ℕ) : ℤ))) = |(c : ℝ)| ^ 2 := by
      intro i _
      have h3ne : (3 : ℝ) ^ (U d - U (i + 1)) ≠ 0 := by positivity
      have h2ane : (2 : ℝ) ^ (T i + r i) ≠ 0 := by positivity
      have h2bne : (2 : ℝ) ^ T i ≠ 0 := by positivity
      simp only [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ (U d - U (i + 1))),
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (T i + r i)),
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ T i),
        zpow_neg, zpow_natCast]
      field_simp [h3ne, h2ane, h2bne]
    rw [hq0_term, Finset.prod_congr rfl hfac, Finset.prod_const, Finset.card_range, ← pow_mul]
    ring
  exact ⟨helim, hprod⟩

/-! ## 2. Fixed-`d` Subspace-to-Altitude Bridges Breaking `#584`'s `O(log L)` Ceiling -/

/-- **Pillar 2a (`n = 3` Subspace Drops `#584`'s Growth Base Below `1.34`):**
Under `r_j + u_{j+1} ≤ (A_j - u_j) + ε * A_{j+1} + C₀` (`0 ≤ ε ≤ 1/100`), the altitude sequence
satisfies `A_n + K₀ ≤ (A_0 + A_1 + K₀) * γ^n` with `1 < γ < 134/100 < log 3 / log 2`. -/
theorem n3_subspace_cuts_altitude_growth_base
    {A u r δ : ℕ → ℝ} {ε C₀ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 100) (hC₀ : 0 ≤ C₀)
    (hA0 : ∀ j : ℕ, 0 ≤ A j)
    (hr0 : ∀ j : ℕ, 0 ≤ r j)
    (hδ1 : ∀ j : ℕ, δ j ≤ 1)
    (hstep : ∀ j : ℕ, A (j + 1) = A j + (Real.log 3 / Real.log 2 - 1) * u j - r j + δ j)
    (hsub : ∀ j : ℕ, r j + u (j + 1) ≤ (A j - u j) + ε * A (j + 1) + C₀) :
    ∃ γ K₀ : ℝ, 1 < γ ∧ γ < 134 / 100 ∧ γ < Real.log 3 / Real.log 2 ∧ 0 ≤ K₀ ∧
      ∀ n : ℕ, A n + K₀ ≤ (A 0 + A 1 + K₀) * γ ^ n := by
  set α : ℝ := Real.log 3 / Real.log 2
  set β : ℝ := α - 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα_gt : (3 / 2 : ℝ) < α := by
    rw [div_lt_div_iff₀ (by norm_num) hlog2_pos]
    have hpow : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ) := by norm_num
    have hlg := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlg; norm_num at hlg; linarith
  have hα_lt : α < (16 / 10 : ℝ) := by
    rw [div_lt_iff₀ hlog2_pos]
    have hpow : (3 : ℝ) ^ (5 : ℕ) < (2 : ℝ) ^ (8 : ℕ) := by norm_num
    have hlg := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlg; norm_num at hlg; linarith
  have hβ_pos : 0 < β := by linarith
  have hβ_lt : β < 6 / 10 := by linarith
  set γ : ℝ := (β * ε + Real.sqrt ((β * ε) ^ 2 + 4 * α)) / 2
  have hdisc_nn : 0 ≤ (β * ε) ^ 2 + 4 * α := by positivity
  have hγ_quad : γ ^ 2 = β * ε * γ + α := by
    have hsq : Real.sqrt ((β * ε) ^ 2 + 4 * α) ^ 2 = (β * ε) ^ 2 + 4 * α := Real.sq_sqrt hdisc_nn
    simp only [γ]
    nlinarith [hsq]
  have hγ_gt1 : 1 < γ := by
    have hrt : 2 < Real.sqrt ((β * ε) ^ 2 + 4 * α) := by
      have : (2 : ℝ) ^ 2 < (β * ε) ^ 2 + 4 * α := by nlinarith
      exact (Real.lt_sqrt (by norm_num)).mpr this
    have hbe_nn : 0 ≤ β * ε := mul_nonneg hβ_pos.le hε0
    simp only [γ]; linarith
  have hγ_lt134 : γ < 134 / 100 := by
    have hbe_le : β * ε ≤ 6 / 1000 := by nlinarith
    have hbe_nn : 0 ≤ β * ε := mul_nonneg hβ_pos.le hε0
    have hrt : Real.sqrt ((β * ε) ^ 2 + 4 * α) < 267 / 100 := by
      have : (β * ε) ^ 2 + 4 * α < (267 / 100 : ℝ) ^ 2 := by nlinarith
      exact (Real.sqrt_lt' (by norm_num)).mpr this
    simp only [γ]; linarith
  set K₀ : ℝ := (β * C₀ + 2) / (β * (1 + ε))
  have hK₀_nn : 0 ≤ K₀ := div_nonneg (by nlinarith) (by nlinarith)
  have hrec2 : ∀ j : ℕ, (A (j + 2) + K₀) ≤ α * (A j + K₀) + β * ε * (A (j + 1) + K₀) := by
    intro j
    have hs1 := hstep j
    have hs2 := hstep (j + 1)
    have hsub_j := hsub j
    have hK_eq : β * (1 + ε) * K₀ = β * C₀ + 2 := mul_div_cancel₀ _ (by nlinarith : β * (1 + ε) ≠ 0)
    have hδj := hδ1 j
    have hδj1 := hδ1 (j + 1)
    have hrj := hr0 j
    have hrj1 := hr0 (j + 1)
    change A (j + 1) = A j + β * u j - r j + δ j at hs1
    change A (j + 2) = A (j + 1) + β * u (j + 1) - r (j + 1) + δ (j + 1) at hs2
    have hbound : A (j + 2) ≤ A j + β * (u j + (r j + u (j + 1))) + 2 := by
      nlinarith
    have hbound2 : A (j + 2) ≤ α * A j + β * ε * A (j + 1) + (β * C₀ + 2) := by
      have : β * (u j + (r j + u (j + 1))) ≤ β * (A j + ε * A (j + 1) + C₀) := by
        exact mul_le_mul_of_nonneg_left (by linarith) hβ_pos.le
      simp only [β] at *
      linarith
    have hαK : α = 1 + β := by ring
    nlinarith [hK_eq, hαK]
  set M₀ : ℝ := A 0 + A 1 + K₀
  have hM₀_nn : 0 ≤ M₀ := by linarith [hA0 0, hA0 1, hK₀_nn]
  have hall : ∀ n : ℕ, A n + K₀ ≤ M₀ * γ ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        match n with
        | 0 =>
            simp [M₀]; linarith [hA0 1]
        | 1 =>
            have : A 1 + K₀ ≤ M₀ * 1 := by simp [M₀]; linarith [hA0 0]
            have hmul : M₀ * 1 ≤ M₀ * γ ^ 1 := by
              rw [pow_one]; exact mul_le_mul_of_nonneg_left hγ_gt1.le hM₀_nn
            linarith
        | j + 2 =>
            have ih0 := ih j (by omega)
            have ih1 := ih (j + 1) (by omega)
            have hr2 := hrec2 j
            calc A (j + 2) + K₀
                ≤ α * (A j + K₀) + β * ε * (A (j + 1) + K₀) := hr2
              _ ≤ α * (M₀ * γ ^ j) + β * ε * (M₀ * γ ^ (j + 1)) := by
                  have h1 : α * (A j + K₀) ≤ α * (M₀ * γ ^ j) :=
                    mul_le_mul_of_nonneg_left ih0 (by linarith)
                  have h2 : β * ε * (A (j + 1) + K₀) ≤ β * ε * (M₀ * γ ^ (j + 1)) :=
                    mul_le_mul_of_nonneg_left ih1 (mul_nonneg hβ_pos.le hε0)
                  linarith
              _ = M₀ * γ ^ j * (α + β * ε * γ) := by rw [pow_succ]; ring
              _ = M₀ * γ ^ j * γ ^ 2 := by rw [hγ_quad]; ring
              _ = M₀ * γ ^ (j + 2) := by rw [pow_add]; ring
  exact ⟨γ, K₀, hγ_gt1, hγ_lt134, by linarith, hK₀_nn, hall⟩

/-- **Pillar 2b (Fixed-`d` Subspace Forces Super-Logarithmic Zero-Runs `k(L) / log L → ∞`):**
If every fixed block size `d ≥ 1` admits `C_d ≥ 0` bounding `d`-block altitude and horizon growth
by `2`, then for every `K : ℝ` there exists `L₀` such that any horizon `L ≥ L₀` covered by
`k = M * d` run-pairs satisfies `k ≥ K * log L / log 2`. -/
theorem fixed_d_subspace_forces_superlogarithmic_zero_runs
    (A S : ℕ → ℝ) (hA0 : 0 ≤ A 0) (hS0 : 0 ≤ S 0)
    (hblock : ∀ d : ℕ, 1 ≤ d → ∃ C_d : ℝ, 0 ≤ C_d ∧
      (∀ m : ℕ, A ((m + 1) * d) ≤ 2 * A (m * d) + C_d) ∧
      (∀ m : ℕ, S ((m + 1) * d) ≤ S (m * d) + 2 * A (m * d) + C_d)) :
    ∀ K : ℝ, ∃ L₀ : ℝ, 1 ≤ L₀ ∧
      ∀ (L : ℝ) (M d : ℕ), L₀ ≤ L → d = Nat.ceil (max 0 K) + 1 →
        L ≤ S (M * d) →
        K * (Real.log L / Real.log 2) ≤ ((M * d : ℕ) : ℝ) := by
  intro K
  set d₀ : ℕ := Nat.ceil (max 0 K) + 1
  have hd₀_ge1 : 1 ≤ d₀ := by omega
  obtain ⟨C_d, hCd_nn, hAstep, hSstep⟩ := hblock d₀ hd₀_ge1
  have hA_bound : ∀ M : ℕ, A (M * d₀) + C_d ≤ (A 0 + C_d) * (2 : ℝ) ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
        have hst := hAstep M
        rw [pow_succ]; linarith
  have hS_bound : ∀ M : ℕ, S (M * d₀) ≤ S 0 + (A 0 + C_d) * (2 : ℝ) ^ (M + 1) := by
    intro M
    induction M with
    | zero =>
        simp; linarith
    | succ M ih =>
        have hst := hSstep M
        have hAm := hA_bound M
        have h2M2 : (2 : ℝ) ^ (M + 1 + 1) = (2 : ℝ) ^ (M + 1) + 2 * (2 : ℝ) ^ M := by
          rw [pow_succ, pow_succ]; ring
        nlinarith [hCd_nn, hst, hAm, ih, h2M2]
  set P : ℝ := S 0 + 2 * (A 0 + C_d) + 1
  have hP_pos : 1 ≤ P := by linarith
  refine ⟨P ^ (d₀ + 1), one_le_pow₀ hP_pos, ?_⟩
  intro L M d hL_ge hd_eq hLS
  subst hd_eq
  have hS_le : L ≤ P * (2 : ℝ) ^ M := by
    have h1 := hS_bound M
    have h2 : S 0 + (A 0 + C_d) * (2 : ℝ) ^ (M + 1) ≤ P * (2 : ℝ) ^ M := by
      have h1M : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
      have h2M : (2 : ℝ) ^ (M + 1) = 2 * (2 : ℝ) ^ M := by rw [pow_succ]; ring
      nlinarith
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge
  have hlg_le : Real.log L ≤ Real.log P + (M : ℝ) * Real.log 2 := by
    have := Real.log_le_log hL_pos hS_le
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at this
    exact this
  have hP_lg : ((d₀ + 1 : ℕ) : ℝ) * Real.log P ≤ Real.log L := by
    have := Real.log_le_log (by positivity) hL_ge
    rw [Real.log_pow] at this
    exact this
  have hM_lb : ((d₀ : ℝ) / ((d₀ + 1 : ℕ) : ℝ)) * (Real.log L / Real.log 2) ≤ (M : ℝ) := by
    have hd1_pos : (0 : ℝ) < ((d₀ + 1 : ℕ) : ℝ) := by positivity
    have h1 : ((d₀ : ℝ) / ((d₀ + 1 : ℕ) : ℝ)) * Real.log L ≤ (M : ℝ) * Real.log 2 := by
      have : Real.log P ≤ Real.log L / ((d₀ + 1 : ℕ) : ℝ) := (le_div_iff₀ hd1_pos).mpr (by linarith)
      have hsub : Real.log L - Real.log P = (d₀ : ℝ) / ((d₀ + 1 : ℕ) : ℝ) * Real.log L +
          (Real.log L / ((d₀ + 1 : ℕ) : ℝ) - Real.log P) := by
        push_cast; field_simp [hd1_pos.ne']; ring
      linarith
    rw [mul_div_assoc']
    exact (div_le_iff₀ hlog2_pos).mpr h1
  have hK_le : K ≤ ((d₀ : ℝ) ^ 2) / ((d₀ + 1 : ℕ) : ℝ) := by
    have hceil : max 0 K ≤ (Nat.ceil (max 0 K) : ℝ) := Nat.le_ceil _
    have hK_max : K ≤ max 0 K := le_max_right 0 K
    have hd₀_r : (d₀ : ℝ) = (Nat.ceil (max 0 K) : ℝ) + 1 := by simp [d₀]
    have hd1_pos : (0 : ℝ) < ((d₀ + 1 : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hd1_pos]
    push_cast
    nlinarith [hceil, hK_max, hd₀_r]
  have hlogL_nn : 0 ≤ Real.log L / Real.log 2 :=
    div_nonneg (Real.log_nonneg (le_trans (one_le_pow₀ hP_pos) hL_ge)) hlog2_pos.le
  calc K * (Real.log L / Real.log 2)
      ≤ (((d₀ : ℝ) ^ 2) / ((d₀ + 1 : ℕ) : ℝ)) * (Real.log L / Real.log 2) :=
        mul_le_mul_of_nonneg_right hK_le hlogL_nn
    _ = (d₀ : ℝ) * (((d₀ : ℝ) / ((d₀ + 1 : ℕ) : ℝ)) * (Real.log L / Real.log 2)) := by ring
    _ ≤ (d₀ : ℝ) * (M : ℝ) := mul_le_mul_of_nonneg_left hM_lb (by positivity)
    _ = ((M * d₀ : ℕ) : ℝ) := by push_cast; ring

/-! ## 3. Exact `x₀`-Free Past-Future Meet-in-the-Middle Integer Lock -/

/-- **Pillar 3 (Exact Past `3`-Adic = Future `2`-Adic MITM Lock Inside `#594`'s Tube):**
For any odd `c ≥ 1`, `x₀ ≥ 1`, `1 ≤ t < L`, writing `x_t = iterOffsetShortcut c t x₀`,
`m₁ = onesTotal t (offsetWord c x₀)`, `m₂ = onesTotal (L - t) (offsetWord c x_t)`:
1. `2^t * x_t ≡ c * wordC t (offsetWord c x₀) [ZMOD 3^m₁]` and
   `3^m₂ * x_t + c * wordC (L - t) (offsetWord c x_t) ≡ 0 [ZMOD 2^(L - t)]`.
2. Whenever `x_t < 3^m₁` and `x_t < 2^(L - t)`, any canonical residues `r₃ ∈ [0, 3^m₁)` and
   `r₂ ∈ [0, 2^(L - t))` satisfying those congruences equal `x_t` (hence `r₃ = r₂`).
3. Inside `#594`'s coupled `x₀ + c ≤ B` strict-ballot tube, `B * (t + 3) ≤ 3 * 2^t` implies
   `x_t < 3^m₁`, and `B * (t + 3) * 3^m₁ ≤ 3 * 2^L` implies `x_t < 2^(L - t)`. -/
theorem interior_split_past_3adic_eq_future_2adic_state
    {c x₀ B L t : ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) (hx₀ : 1 ≤ x₀)
    (ht1 : 1 ≤ t) (htL : t < L) :
    let w := offsetWord (c : ℤ) (x₀ : ℤ)
    let x_t := iterOffsetShortcut (c : ℤ) t (x₀ : ℤ)
    let m₁ := onesTotal t w
    let m₂ := onesTotal (L - t) (offsetWord (c : ℤ) x_t)
    (2 : ℤ) ^ t * x_t ≡ (c : ℤ) * (wordC t w : ℤ) [ZMOD (3 : ℤ) ^ m₁] ∧
      (3 : ℤ) ^ m₂ * x_t + (c : ℤ) * (wordC (L - t) (offsetWord (c : ℤ) x_t) : ℤ) ≡
        0 [ZMOD (2 : ℤ) ^ (L - t)] ∧
      (∀ r₃ r₂ : ℤ,
        0 ≤ r₃ → r₃ < (3 : ℤ) ^ m₁ →
        (2 : ℤ) ^ t * r₃ ≡ (c : ℤ) * (wordC t w : ℤ) [ZMOD (3 : ℤ) ^ m₁] →
        0 ≤ r₂ → r₂ < (2 : ℤ) ^ (L - t) →
        (3 : ℤ) ^ m₂ * r₂ + (c : ℤ) * (wordC (L - t) (offsetWord (c : ℤ) x_t) : ℤ) ≡
          0 [ZMOD (2 : ℤ) ^ (L - t)] →
        x_t < (3 : ℤ) ^ m₁ → x_t < (2 : ℤ) ^ (L - t) →
        r₃ = x_t ∧ r₂ = x_t ∧ r₃ = r₂) ∧
      (x₀ + c ≤ B → IsStrictBallotWord L w →
        ((B : ℤ) * ((t : ℤ) + 3) ≤ 3 * (2 : ℤ) ^ t → x_t < (3 : ℤ) ^ m₁) ∧
        ((B : ℤ) * ((t : ℤ) + 3) * (3 : ℤ) ^ m₁ ≤ 3 * (2 : ℤ) ^ L → x_t < (2 : ℤ) ^ (L - t))) := by
  intro w x_t m₁ m₂
  have hc_zodd : (c : ℤ) % 2 = 1 := by exact_mod_cast hc_odd
  have hc_zpos : (0 : ℤ) < (c : ℤ) := by exact_mod_cast hc_pos
  have hx₀_zpos : (0 : ℤ) < (x₀ : ℤ) := by exact_mod_cast hx₀
  have hxt_pos : 0 < x_t := iterOffsetShortcut_pos_of_pos hc_zpos hc_zodd hx₀_zpos t
  have hpast_eq := iterOffsetShortcut_unshifted_block_eq hc_zodd t (x₀ : ℤ)
  have hfut_eq := iterOffsetShortcut_unshifted_block_eq hc_zodd (L - t) x_t
  have hpast_mod : (2 : ℤ) ^ t * x_t ≡ (c : ℤ) * (wordC t w : ℤ) [ZMOD (3 : ℤ) ^ m₁] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-(x₀ : ℤ), ?_⟩
    change (2 : ℤ) ^ t * x_t = (3 : ℤ) ^ m₁ * (x₀ : ℤ) + (c : ℤ) * (wordC t w : ℤ) at hpast_eq
    linarith
  have hfut_mod : (3 : ℤ) ^ m₂ * x_t + (c : ℤ) * (wordC (L - t) (offsetWord (c : ℤ) x_t) : ℤ) ≡
      0 [ZMOD (2 : ℤ) ^ (L - t)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-iterOffsetShortcut (c : ℤ) (L - t) x_t, ?_⟩
    change (2 : ℤ) ^ (L - t) * iterOffsetShortcut (c : ℤ) (L - t) x_t =
      (3 : ℤ) ^ m₂ * x_t + (c : ℤ) * (wordC (L - t) (offsetWord (c : ℤ) x_t) : ℤ) at hfut_eq
    linarith
  have huniq : ∀ r₃ r₂ : ℤ,
      0 ≤ r₃ → r₃ < (3 : ℤ) ^ m₁ →
      (2 : ℤ) ^ t * r₃ ≡ (c : ℤ) * (wordC t w : ℤ) [ZMOD (3 : ℤ) ^ m₁] →
      0 ≤ r₂ → r₂ < (2 : ℤ) ^ (L - t) →
      (3 : ℤ) ^ m₂ * r₂ + (c : ℤ) * (wordC (L - t) (offsetWord (c : ℤ) x_t) : ℤ) ≡
        0 [ZMOD (2 : ℤ) ^ (L - t)] →
      x_t < (3 : ℤ) ^ m₁ → x_t < (2 : ℤ) ^ (L - t) →
      r₃ = x_t ∧ r₂ = x_t ∧ r₃ = r₂ := by
    intro r₃ r₂ hr3_0 hr3_hi hr3_m hr2_0 hr2_hi hr2_m hxt_3 hxt_2
    have hcop23 : IsCoprime ((2 : ℤ) ^ t) ((3 : ℤ) ^ m₁) :=
      (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩).pow
    have hr3_d : (3 : ℤ) ^ m₁ ∣ r₃ - x_t := by
      have hm : (2 : ℤ) ^ t * x_t ≡ (2 : ℤ) ^ t * r₃ [ZMOD (3 : ℤ) ^ m₁] :=
        hpast_mod.trans hr3_m.symm
      have hd : (3 : ℤ) ^ m₁ ∣ (2 : ℤ) ^ t * (r₃ - x_t) := by
        rw [Int.modEq_iff_dvd] at hm
        have heq : (2 : ℤ) ^ t * (r₃ - x_t) = (2 : ℤ) ^ t * r₃ - (2 : ℤ) ^ t * x_t := by ring
        rw [heq]; exact hm
      exact hcop23.symm.dvd_of_dvd_mul_left hd
    have hr3_eq : r₃ = x_t := by
      rcases hr3_d with ⟨k, hk⟩
      have hpos3 : (0 : ℤ) < (3 : ℤ) ^ m₁ := by positivity
      have hk0 : k = 0 := by nlinarith
      subst hk0; linarith
    have hcop32 : IsCoprime ((3 : ℤ) ^ m₂) ((2 : ℤ) ^ (L - t)) :=
      (show IsCoprime (3 : ℤ) 2 from ⟨1, -1, by norm_num⟩).pow
    have hr2_d : (2 : ℤ) ^ (L - t) ∣ r₂ - x_t := by
      have hm : (3 : ℤ) ^ m₂ * x_t + (c : ℤ) * (wordC (L - t) (offsetWord (c : ℤ) x_t) : ℤ) ≡
          (3 : ℤ) ^ m₂ * r₂ + (c : ℤ) * (wordC (L - t) (offsetWord (c : ℤ) x_t) : ℤ)
          [ZMOD (2 : ℤ) ^ (L - t)] := hfut_mod.trans hr2_m.symm
      have hd : (2 : ℤ) ^ (L - t) ∣ (3 : ℤ) ^ m₂ * (r₂ - x_t) := by
        rw [Int.modEq_iff_dvd] at hm
        have heq : (3 : ℤ) ^ m₂ * (r₂ - x_t) =
            ((3 : ℤ) ^ m₂ * r₂ + (c : ℤ) * (wordC (L - t) (offsetWord (c : ℤ) x_t) : ℤ)) -
              ((3 : ℤ) ^ m₂ * x_t + (c : ℤ) * (wordC (L - t) (offsetWord (c : ℤ) x_t) : ℤ)) := by ring
        rw [heq]; exact hm
      exact hcop32.symm.dvd_of_dvd_mul_left hd
    have hr2_eq : r₂ = x_t := by
      rcases hr2_d with ⟨k, hk⟩
      have hpos2 : (0 : ℤ) < (2 : ℤ) ^ (L - t) := by positivity
      have hk0 : k = 0 := by nlinarith
      subst hk0; linarith
    exact ⟨hr3_eq, hr2_eq, hr3_eq.trans hr2_eq.symm⟩
  have htube_imp : x₀ + c ≤ B → IsStrictBallotWord L w →
      ((B : ℤ) * ((t : ℤ) + 3) ≤ 3 * (2 : ℤ) ^ t → x_t < (3 : ℤ) ^ m₁) ∧
      ((B : ℤ) * ((t : ℤ) + 3) * (3 : ℤ) ^ m₁ ≤ 3 * (2 : ℤ) ^ L → x_t < (2 : ℤ) ^ (L - t)) := by
    intro hscale hstrict
    have htb := (positive_offset_shifted_state_tube_bound hc_pos hc_odd hscale hstrict ht1 (by omega)).2
    change 3 * (2 : ℤ) ^ t * (x_t + c) < (3 : ℤ) ^ m₁ * ((B : ℤ) * ((t : ℤ) + 3)) at htb
    have h3xt : 3 * (2 : ℤ) ^ t * x_t < (3 : ℤ) ^ m₁ * ((B : ℤ) * ((t : ℤ) + 3)) := by
      have : 0 < 3 * (2 : ℤ) ^ t * (c : ℤ) := by positivity
      linarith
    refine ⟨fun h3 => ?_, fun h2 => ?_⟩
    · have hle : (3 : ℤ) ^ m₁ * ((B : ℤ) * ((t : ℤ) + 3)) ≤ (3 : ℤ) ^ m₁ * (3 * (2 : ℤ) ^ t) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have hpos : (0 : ℤ) < 3 * (2 : ℤ) ^ t := by positivity
      nlinarith
    · have h2L : (2 : ℤ) ^ L = (2 : ℤ) ^ t * (2 : ℤ) ^ (L - t) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [h2L] at h2
      have hpos : (0 : ℤ) < 3 * (2 : ℤ) ^ t := by positivity
      nlinarith
  exact ⟨hpast_mod, hfut_mod, huniq, htube_imp⟩

/-! ## 4. Exact `#596` Aperiodic Disjoint Orbit Partition, Linear Balance, & Local-Time Law -/

/-- **Pillar 4 (Exact `#596` Aperiodic Disjoint Partition, Linear Balance, & Local-Time Law):**
For any aperiodic `3x + 1` shortcut orbit prefix `x_0, ..., x_L`:
1. `(3 A_odd' + 1)` and `A_even'` are disjoint and their union equals `2(A \ {x₀})`.
2. `∑_{odd} x_t - ∑_{even} x_t = 2 x_L - 2 x_0 - m_L`.
3. For every threshold `M : ℕ`, odd upward crossings minus even downward crossings equal
   `1_{M < x_L} - 1_{M < x_0}`. -/
theorem aperiodic_orbit_disjoint_image_partition_and_level_crossing
    {x₀ L : ℕ}
    (haper : ∀ s t : ℕ, s < t → t ≤ L → iterShortcut s x₀ ≠ iterShortcut t x₀) :
    let oddSet := (Finset.range L).filter (fun t => iterShortcut t x₀ % 2 = 1)
    let evenSet := (Finset.range L).filter (fun t => iterShortcut t x₀ % 2 = 0)
    Disjoint (oddSet.image (fun t => 3 * iterShortcut t x₀ + 1))
        (evenSet.image (fun t => iterShortcut t x₀)) ∧
      oddSet.image (fun t => 3 * iterShortcut t x₀ + 1) ∪
          evenSet.image (fun t => iterShortcut t x₀) =
        (Finset.Icc 1 L).image (fun t => 2 * iterShortcut t x₀) ∧
      (∑ t ∈ oddSet, (iterShortcut t x₀ : ℤ)) - (∑ t ∈ evenSet, (iterShortcut t x₀ : ℤ)) =
        2 * (iterShortcut L x₀ : ℤ) - 2 * (x₀ : ℤ) -
          (onesTotal L (fun k => (iterShortcut k x₀ % 2 == 1)) : ℤ) ∧
      (∀ M : ℕ,
        (((Finset.range L).filter (fun t =>
          iterShortcut t x₀ % 2 = 1 ∧ iterShortcut t x₀ ≤ M ∧
            M < (3 * iterShortcut t x₀ + 1) / 2)).card : ℤ) -
        (((Finset.range L).filter (fun t =>
          iterShortcut t x₀ % 2 = 0 ∧ M < iterShortcut t x₀ ∧
            iterShortcut t x₀ / 2 ≤ M)).card : ℤ) =
        (if M < iterShortcut L x₀ then (1 : ℤ) else 0) - (if M < x₀ then (1 : ℤ) else 0)) := by
  intro oddSet evenSet
  have hstep_val : ∀ t : ℕ,
      (if iterShortcut t x₀ % 2 = 1 then 3 * iterShortcut t x₀ + 1 else iterShortcut t x₀) =
        2 * iterShortcut (t + 1) x₀ := by
    intro t
    rw [iterShortcut_succ_right]
    by_cases h : iterShortcut t x₀ % 2 = 1
    · simp only [h, shortcutStep, ↓reduceIte]
      norm_num
      omega
    · have hev : iterShortcut t x₀ % 2 = 0 := by omega
      simp only [hev, shortcutStep, ↓reduceIte]
      norm_num
      omega
  have hdisj : Disjoint (oddSet.image (fun t => 3 * iterShortcut t x₀ + 1))
      (evenSet.image (fun t => iterShortcut t x₀)) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_image.mp hy1 with ⟨s, hs, rfl⟩
    rcases Finset.mem_image.mp hy2 with ⟨t, ht, hst⟩
    have hs_mem := Finset.mem_filter.mp hs
    have ht_mem := Finset.mem_filter.mp ht
    have hs_lt : s < L := Finset.mem_range.mp hs_mem.1
    have ht_lt : t < L := Finset.mem_range.mp ht_mem.1
    have h2eq : 2 * iterShortcut (s + 1) x₀ = 2 * iterShortcut (t + 1) x₀ := by
      have h1 := hstep_val s
      have h2 := hstep_val t
      have ht_ne : iterShortcut t x₀ % 2 ≠ 1 := by omega
      simp only [hs_mem.2, ↓reduceIte] at h1
      simp only [ht_ne, ↓reduceIte] at h2
      omega
    have heq_next : iterShortcut (s + 1) x₀ = iterShortcut (t + 1) x₀ := by omega
    have hst_eq : s = t := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact haper (s + 1) (t + 1) (by omega) (by omega) heq_next
      · exact haper (t + 1) (s + 1) (by omega) (by omega) heq_next.symm
    subst hst_eq
    omega
  have hunion : oddSet.image (fun t => 3 * iterShortcut t x₀ + 1) ∪
      evenSet.image (fun t => iterShortcut t x₀) =
      (Finset.Icc 1 L).image (fun t => 2 * iterShortcut t x₀) := by
    ext y
    simp only [oddSet, evenSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro (⟨s, ⟨hsL, hso⟩, rfl⟩ | ⟨t, ⟨htL, hte⟩, rfl⟩)
      · refine ⟨s + 1, ⟨by omega, by omega⟩, ?_⟩
        have h1 := hstep_val s; simp only [hso, ↓reduceIte] at h1; exact h1.symm
      · refine ⟨t + 1, ⟨by omega, by omega⟩, ?_⟩
        have h2 := hstep_val t; have hne : iterShortcut t x₀ % 2 ≠ 1 := by omega
        simp only [hne, ↓reduceIte] at h2; exact h2.symm
    · rintro ⟨k, ⟨hk1, hkL⟩, rfl⟩
      let s := k - 1
      have hsk : s + 1 = k := by omega
      rw [← hsk]
      by_cases hso : iterShortcut s x₀ % 2 = 1
      · left; refine ⟨s, ⟨by omega, hso⟩, ?_⟩
        have h1 := hstep_val s; simp only [hso, ↓reduceIte] at h1; exact h1
      · right; refine ⟨s, ⟨by omega, by omega⟩, ?_⟩
        have h2 := hstep_val s; simp only [hso, ↓reduceIte] at h2; exact h2
  have hbal : (∑ t ∈ oddSet, (iterShortcut t x₀ : ℤ)) - (∑ t ∈ evenSet, (iterShortcut t x₀ : ℤ)) =
      2 * (iterShortcut L x₀ : ℤ) - 2 * (x₀ : ℤ) -
        (onesTotal L (fun k => (iterShortcut k x₀ % 2 == 1)) : ℤ) := by
    have hind : ∀ n : ℕ,
        (∑ t ∈ (Finset.range n).filter (fun t => iterShortcut t x₀ % 2 = 1), (iterShortcut t x₀ : ℤ)) -
        (∑ t ∈ (Finset.range n).filter (fun t => iterShortcut t x₀ % 2 = 0), (iterShortcut t x₀ : ℤ)) =
        2 * (iterShortcut n x₀ : ℤ) - 2 * (x₀ : ℤ) -
          (onesTotal n (fun k => (iterShortcut k x₀ % 2 == 1)) : ℤ) := by
      intro n
      induction n with
      | zero => simp [iterShortcut, onesTotal]
      | succ n ih =>
          rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert, onesTotal_succ]
          have hst := hstep_val n
          by_cases h : iterShortcut n x₀ % 2 = 1
          · have hnm : n ∉ (Finset.range n).filter (fun t => iterShortcut t x₀ % 2 = 1) := by simp
            simp only [h, ↓reduceIte, beq_iff_eq, Finset.sum_insert hnm, Nat.cast_add, Nat.cast_one]
            norm_num
            simp only [h, ↓reduceIte] at hst
            have hst_z : (3 : ℤ) * (iterShortcut n x₀ : ℤ) + 1 = 2 * (iterShortcut (n + 1) x₀ : ℤ) := by
              exact_mod_cast hst
            linarith
          · have h0 : iterShortcut n x₀ % 2 = 0 := by omega
            have hnm : n ∉ (Finset.range n).filter (fun t => iterShortcut t x₀ % 2 = 0) := by simp
            simp only [h0, ↓reduceIte, beq_iff_eq, Finset.sum_insert hnm]
            norm_num
            simp only [h, ↓reduceIte] at hst
            have hst_z : (iterShortcut n x₀ : ℤ) = 2 * (iterShortcut (n + 1) x₀ : ℤ) := by
              exact_mod_cast hst
            linarith
    exact hind L
  have hlt_law : ∀ M : ℕ,
      (((Finset.range L).filter (fun t =>
        iterShortcut t x₀ % 2 = 1 ∧ iterShortcut t x₀ ≤ M ∧
          M < (3 * iterShortcut t x₀ + 1) / 2)).card : ℤ) -
      (((Finset.range L).filter (fun t =>
        iterShortcut t x₀ % 2 = 0 ∧ M < iterShortcut t x₀ ∧
          iterShortcut t x₀ / 2 ≤ M)).card : ℤ) =
      (if M < iterShortcut L x₀ then (1 : ℤ) else 0) - (if M < x₀ then (1 : ℤ) else 0) := by
    intro M
    have hind : ∀ n : ℕ,
        (((Finset.range n).filter (fun t =>
          iterShortcut t x₀ % 2 = 1 ∧ iterShortcut t x₀ ≤ M ∧
            M < (3 * iterShortcut t x₀ + 1) / 2)).card : ℤ) -
        (((Finset.range n).filter (fun t =>
          iterShortcut t x₀ % 2 = 0 ∧ M < iterShortcut t x₀ ∧
            iterShortcut t x₀ / 2 ≤ M)).card : ℤ) =
        (if M < iterShortcut n x₀ then (1 : ℤ) else 0) - (if M < x₀ then (1 : ℤ) else 0) := by
      intro n
      induction n with
      | zero =>
          simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
            iterShortcut]
          by_cases hM : M < x₀ <;> simp [hM]
      | succ n ih =>
          rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
          have hst := hstep_val n
          by_cases ho : iterShortcut n x₀ % 2 = 1
          · simp only [ho, ↓reduceIte] at hst
            have hnext : iterShortcut (n + 1) x₀ = (3 * iterShortcut n x₀ + 1) / 2 := by omega
            have hnm1 : n ∉ (Finset.range n).filter (fun t =>
              iterShortcut t x₀ % 2 = 1 ∧ iterShortcut t x₀ ≤ M ∧
                M < (3 * iterShortcut t x₀ + 1) / 2) := by simp
            by_cases hc1 : iterShortcut n x₀ ≤ M ∧ M < (3 * iterShortcut n x₀ + 1) / 2
            · simp only [ho, ↓reduceIte, hc1, and_self,
                Finset.card_insert_of_notMem hnm1, Nat.cast_add, Nat.cast_one]
              norm_num
              rw [hnext]
              have hnotM : ¬ (M < iterShortcut n x₀) := by omega
              simp only [hc1.2, hnotM, ↓reduceIte] at ih ⊢
              linarith
            · simp only [ho, ↓reduceIte, hc1, and_false]
              norm_num
              rw [hnext]
              have hiff : M < (3 * iterShortcut n x₀ + 1) / 2 ↔ M < iterShortcut n x₀ := by omega
              simp only [hiff]
              linarith
          · have hev : iterShortcut n x₀ % 2 = 0 := by omega
            simp only [ho, ↓reduceIte] at hst
            have hnext : iterShortcut (n + 1) x₀ = iterShortcut n x₀ / 2 := by omega
            have hnm2 : n ∉ (Finset.range n).filter (fun t =>
              iterShortcut t x₀ % 2 = 0 ∧ M < iterShortcut t x₀ ∧
                iterShortcut t x₀ / 2 ≤ M) := by simp
            by_cases hc2 : M < iterShortcut n x₀ ∧ iterShortcut n x₀ / 2 ≤ M
            · simp only [hev, ↓reduceIte, hc2, and_self,
                Finset.card_insert_of_notMem hnm2, Nat.cast_add, Nat.cast_one]
              norm_num
              rw [hnext]
              have hnot_lt : ¬ (M < iterShortcut n x₀ / 2) := by omega
              simp only [hnot_lt, hc2.1, ↓reduceIte] at ih ⊢
              linarith
            · simp only [hev, ↓reduceIte, hc2, and_false]
              norm_num
              rw [hnext]
              have hiff : M < iterShortcut n x₀ / 2 ↔ M < iterShortcut n x₀ := by omega
              simp only [hiff]
              linarith
    exact hind L
  exact ⟨hdisj, hunion, hbal, hlt_law⟩

/-! ## 5. Principal Declaration `#597` -/

/-- **Principal Declaration `#597` (`Side A` Structural Framing & Super-Logarithmic Subspace Bridges):**
Synthesises unconditional odd-Mersenne reflection, exact `d`-step elimination & `(2d + 1)`-coordinate
`S`-adic product cancellation, the `n = 3` (`< 1.34`) and fixed-`d` (`k(L) / log L → ∞`)
Subspace-to-zero-run bridges, the `x₀`-free past-future MITM integer lock inside `#594`'s tube, and
the exact `#596` aperiodic disjoint image partition, linear balance, and local-time law. -/
theorem multirun_adelic_subspace_ceiling_and_mitm_core :
    (∀ {u r u₁ : ℕ} {q₁ : ℤ},
      Odd u → 1 ≤ r → 1 ≤ u₁ →
      (2 : ℤ) ^ r ∣ (3 : ℤ) ^ u - 1 →
      (2 : ℤ) ^ (r + u₁) * q₁ - (3 : ℤ) ^ u = (2 : ℤ) ^ r - 1 →
      r = 1 ∧ u₁ = 1) ∧
    (∀ {d : ℕ} {c : ℤ} {u r : ℕ → ℕ} {q : ℕ → ℤ},
      (∀ i : ℕ, i < d →
        (2 : ℤ) ^ (r i + u (i + 1)) * q (i + 1) - (3 : ℤ) ^ (u i) * q i =
          c * ((2 : ℤ) ^ (r i) - 1)) →
      let U : ℕ → ℕ := fun m => ∑ i ∈ Finset.range m, u i
      let T : ℕ → ℕ := fun m => ∑ i ∈ Finset.range m, (r i + u (i + 1))
      (2 : ℤ) ^ T d * q d - (3 : ℤ) ^ U d * q 0 =
          c * ∑ i ∈ Finset.range d,
            (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ T i * ((2 : ℤ) ^ (r i) - 1) ∧
        ((2 : ℝ) ^ T d)⁻¹ *
            (|(3 : ℝ) ^ U d * (q 0 : ℝ)| * (3 : ℝ) ^ (-(U d : ℤ))) *
            (∏ i ∈ Finset.range d,
              (|(c : ℝ) * (3 : ℝ) ^ (U d - U (i + 1)) * (2 : ℝ) ^ (T i + r i)| *
                (2 : ℝ) ^ (-((T i + r i : ℕ) : ℤ)) *
                (3 : ℝ) ^ (-((U d - U (i + 1) : ℕ) : ℤ))) *
              (|-(c : ℝ) * (3 : ℝ) ^ (U d - U (i + 1)) * (2 : ℝ) ^ T i| *
                (2 : ℝ) ^ (-((T i : ℕ) : ℤ)) *
                (3 : ℝ) ^ (-((U d - U (i + 1) : ℕ) : ℤ)))) =
          (|(c : ℝ)| ^ (2 * d) * |(q 0 : ℝ)|) / (2 : ℝ) ^ T d) ∧
    (∀ {A u r δ : ℕ → ℝ} {ε C₀ : ℝ},
      0 ≤ ε → ε ≤ 1 / 100 → 0 ≤ C₀ →
      (∀ j : ℕ, 0 ≤ A j) → (∀ j : ℕ, 0 ≤ r j) → (∀ j : ℕ, δ j ≤ 1) →
      (∀ j : ℕ, A (j + 1) = A j + (Real.log 3 / Real.log 2 - 1) * u j - r j + δ j) →
      (∀ j : ℕ, r j + u (j + 1) ≤ (A j - u j) + ε * A (j + 1) + C₀) →
      ∃ γ K₀ : ℝ, 1 < γ ∧ γ < 134 / 100 ∧ γ < Real.log 3 / Real.log 2 ∧ 0 ≤ K₀ ∧
        ∀ n : ℕ, A n + K₀ ≤ (A 0 + A 1 + K₀) * γ ^ n) ∧
    (∀ (A S : ℕ → ℝ), 0 ≤ A 0 → 0 ≤ S 0 →
      (∀ d : ℕ, 1 ≤ d → ∃ C_d : ℝ, 0 ≤ C_d ∧
        (∀ m : ℕ, A ((m + 1) * d) ≤ 2 * A (m * d) + C_d) ∧
        (∀ m : ℕ, S ((m + 1) * d) ≤ S (m * d) + 2 * A (m * d) + C_d)) →
      ∀ K : ℝ, ∃ L₀ : ℝ, 1 ≤ L₀ ∧
        ∀ (L : ℝ) (M d : ℕ), L₀ ≤ L → d = Nat.ceil (max 0 K) + 1 →
          L ≤ S (M * d) →
          K * (Real.log L / Real.log 2) ≤ ((M * d : ℕ) : ℝ)) ∧
    (∀ {c x₀ B L t : ℕ}, 1 ≤ c → c % 2 = 1 → 1 ≤ x₀ → 1 ≤ t → t < L →
      let w := offsetWord (c : ℤ) (x₀ : ℤ)
      let x_t := iterOffsetShortcut (c : ℤ) t (x₀ : ℤ)
      let m₁ := onesTotal t w
      let m₂ := onesTotal (L - t) (offsetWord (c : ℤ) x_t)
      (2 : ℤ) ^ t * x_t ≡ (c : ℤ) * (wordC t w : ℤ) [ZMOD (3 : ℤ) ^ m₁] ∧
        (3 : ℤ) ^ m₂ * x_t + (c : ℤ) * (wordC (L - t) (offsetWord (c : ℤ) x_t) : ℤ) ≡
          0 [ZMOD (2 : ℤ) ^ (L - t)] ∧
        (∀ r₃ r₂ : ℤ,
          0 ≤ r₃ → r₃ < (3 : ℤ) ^ m₁ →
          (2 : ℤ) ^ t * r₃ ≡ (c : ℤ) * (wordC t w : ℤ) [ZMOD (3 : ℤ) ^ m₁] →
          0 ≤ r₂ → r₂ < (2 : ℤ) ^ (L - t) →
          (3 : ℤ) ^ m₂ * r₂ + (c : ℤ) * (wordC (L - t) (offsetWord (c : ℤ) x_t) : ℤ) ≡
            0 [ZMOD (2 : ℤ) ^ (L - t)] →
          x_t < (3 : ℤ) ^ m₁ → x_t < (2 : ℤ) ^ (L - t) →
          r₃ = x_t ∧ r₂ = x_t ∧ r₃ = r₂) ∧
        (x₀ + c ≤ B → IsStrictBallotWord L w →
          ((B : ℤ) * ((t : ℤ) + 3) ≤ 3 * (2 : ℤ) ^ t → x_t < (3 : ℤ) ^ m₁) ∧
          ((B : ℤ) * ((t : ℤ) + 3) * (3 : ℤ) ^ m₁ ≤ 3 * (2 : ℤ) ^ L → x_t < (2 : ℤ) ^ (L - t)))) ∧
    (∀ {x₀ L : ℕ},
      (∀ s t : ℕ, s < t → t ≤ L → iterShortcut s x₀ ≠ iterShortcut t x₀) →
      let oddSet := (Finset.range L).filter (fun t => iterShortcut t x₀ % 2 = 1)
      let evenSet := (Finset.range L).filter (fun t => iterShortcut t x₀ % 2 = 0)
      Disjoint (oddSet.image (fun t => 3 * iterShortcut t x₀ + 1))
          (evenSet.image (fun t => iterShortcut t x₀)) ∧
        oddSet.image (fun t => 3 * iterShortcut t x₀ + 1) ∪
            evenSet.image (fun t => iterShortcut t x₀) =
          (Finset.Icc 1 L).image (fun t => 2 * iterShortcut t x₀) ∧
        (∑ t ∈ oddSet, (iterShortcut t x₀ : ℤ)) - (∑ t ∈ evenSet, (iterShortcut t x₀ : ℤ)) =
          2 * (iterShortcut L x₀ : ℤ) - 2 * (x₀ : ℤ) -
            (onesTotal L (fun k => (iterShortcut k x₀ % 2 == 1)) : ℤ) ∧
        (∀ M : ℕ,
          (((Finset.range L).filter (fun t =>
            iterShortcut t x₀ % 2 = 1 ∧ iterShortcut t x₀ ≤ M ∧
              M < (3 * iterShortcut t x₀ + 1) / 2)).card : ℤ) -
          (((Finset.range L).filter (fun t =>
            iterShortcut t x₀ % 2 = 0 ∧ M < iterShortcut t x₀ ∧
              iterShortcut t x₀ / 2 ≤ M)).card : ℤ) =
          (if M < iterShortcut L x₀ then (1 : ℤ) else 0) - (if M < x₀ then (1 : ℤ) else 0))) :=
  ⟨fun hu hr hu₁ hd hrc => odd_mersenne_spike_forces_unit_drop_and_unit_next_run hu hr hu₁ hd hrc,
   fun hrc => multirun_d_step_elimination_and_exact_s_adic_product hrc,
   fun hε0 hε1 hC₀ hA0 hr0 hδ1 hst hsb =>
     n3_subspace_cuts_altitude_growth_base hε0 hε1 hC₀ hA0 hr0 hδ1 hst hsb,
   fun A S hA0 hS0 hbl => fixed_d_subspace_forces_superlogarithmic_zero_runs A S hA0 hS0 hbl,
   fun hc hco hx ht1 htL => interior_split_past_3adic_eq_future_2adic_state hc hco hx ht1 htL,
   fun ha => aperiodic_orbit_disjoint_image_partition_and_level_crossing ha⟩

end

end CollatzAnalytic.MultiRunAdelicProductSubspaceCeilingAndMitmCore

/- APAF Bioinformatics | MultiRunAdelicProductSubspaceCeilingAndMitmCore.lean | Approved | 2026-12-19 -/
