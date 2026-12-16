/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SupercriticalConeSeriesSandwichAndParityFreeABCCore

/-!
# Supercritical Sublevel Linear Rank Growth & Tandem-Climb `EffectiveABC` Repulsion (`#453`)

Resolves Tier 3C Open Question 2 from Campaign 63 (`#447`):
1. **Supercritical Sublevel Occupation Cap, Vanishing Tail `H_N(u) → 0`, & Linear Rearranged Growth:**
   Inside any harmonic-convergent supercritical orbit (`∑ 1 / u(t) ≤ C`):
   - Every finite set `S` of post-`N` steps with `u(N + k + 1) ≤ B` satisfies `|S| ≤ B * H_N(u)`.
   - `0 < H_N(u)` and `Tendsto (syrFullHarmonicTail u) atTop (nhds 0)`.
   - Across any nonempty finite post-`N` step set `S`, `max_{k ∈ S} u(N + k + 1) ≥ |S| / H_N(u)`,
     with linear rearranged slope `1 / H_N(u) → +∞` as `N → ∞`.
   - For every `η > 0`, `|{k : 2^{ΔS_{k+1}(N)} / 3^{k+1} ≥ η}| ≤ η^{-1} exp(V_N) (u(N) + 1) H_N(u)`.
2. **Exact `1`-Valley Tandem-Climb Cancellation & `EffectiveABC` Radical Collapse (`0` Extra Premises):**
   Whenever `u(N) + 1 = 2^{K_1 + 1} m_0` executes `K_1` consecutive `a = 1` climb steps, drops by
   one valley `a ≥ 2`, and starts a `K_2`-climb `u(N + K_1 + 1) + 1 = 2^{K_2 + 1} m_1`, the entire
   `2^{K_1 + 1}` factor cancels identically (`0` premises):
   `3^{K_1 + 1} m_0 + (2^{a - 1} - 1) = 2^{a + K_2} m_1`.
   Since both `3^{K_1 + 1}` and `2^{a + K_2}` collapse inside `radNat`, `EffectiveABCHypothesis`
   repels `2^{a + K_2} ≤ K_ε (6 * radNat m_0 * radNat (2^{a - 1} - 1))^{1 + ε} * m_1^ε`.
-/

namespace CollatzAnalytic.SupercriticalLinearRankGrowthAndTandemClimbABCCore

open scoped BigOperators
open Filter
open CollatzAnalytic
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.BackwardTreeGenerationDisjointnessAndPathExcessBase
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.ConstantGapValleyABCRadicalAndF3SeparationCore
open CollatzAnalytic.EffectiveABCCompositeRadicalAndTwoBlockCarryCore
open CollatzAnalytic.SupercriticalConeSeriesSandwichAndParityFreeABCCore

/-! ## 1. Supercritical Sublevel Occupation Cap, `H_N(u) → 0`, & Linear Rank Growth -/

private lemma tail_harmonic_summable_of_bound {u : ℕ → ℕ} (_hu : IsNonperiodicSyracuseOrbit u)
    {C : ℝ} (hser : ∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C) (N : ℕ) :
    Summable (fun k : ℕ => (1 : ℝ) / (u (N + k + 1) : ℝ)) := by
  refine summable_of_sum_range_le (c := C) (fun k => by positivity) (fun m => ?_)
  have hinj :
      ∑ k ∈ Finset.range m, (1 : ℝ) / (u (N + k + 1) : ℝ) =
        ∑ t ∈ Finset.Icc (N + 1) (N + m), (1 : ℝ) / (u t : ℝ) := by
    refine Finset.sum_bij (fun k _ => N + k + 1)
      (fun k hk => by simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega)
      (fun _ _ _ _ h => by omega)
      (fun t ht => ⟨t - (N + 1), by simp only [Finset.mem_Icc, Finset.mem_range] at ht ⊢; omega, by
        simp only [Finset.mem_Icc] at ht; omega⟩)
      (fun _ _ => rfl)
  rw [hinj]
  have hsub : Finset.Icc (N + 1) (N + m) ⊆ Finset.Icc 1 (N + m) := by
    intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    (hser (N + m))

private lemma syrFullHarmonicTail_pos {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {C : ℝ} (hser : ∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C) (N : ℕ) :
    0 < syrFullHarmonicTail u N := by
  have hs := tail_harmonic_summable_of_bound hu hser N
  have hpos0 : (0 : ℝ) < (1 : ℝ) / (u (N + 0 + 1) : ℝ) := by
    have hu1 : 0 < u (N + 0 + 1) := (hu.1 (N + 0 + 1)).1
    exact_mod_cast (by positivity : (0 : ℝ) < (1 : ℝ) / (u (N + 0 + 1) : ℝ))
  have hle : (1 : ℝ) / (u (N + 0 + 1) : ℝ) ≤ syrFullHarmonicTail u N :=
    Summable.le_tsum hs 0 (fun _ _ => by positivity)
  linarith

private lemma syrFullHarmonicTail_tendsto_zero {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {C : ℝ} (hser : ∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C) :
    Tendsto (syrFullHarmonicTail u) atTop (nhds 0) := by
  have hs := tail_harmonic_summable_of_bound hu hser 0
  have hs_shift : Summable (fun m : ℕ => (1 : ℝ) / (u (m + 1) : ℝ)) := by
    simpa only [zero_add] using hs
  let S_tot : ℝ := ∑' m : ℕ, (1 : ℝ) / (u (m + 1) : ℝ)
  have heq : ∀ N : ℕ, syrFullHarmonicTail u N =
      S_tot - ∑ m ∈ Finset.range N, (1 : ℝ) / (u (m + 1) : ℝ) := by
    intro N
    have hsplit := hs_shift.sum_add_tsum_nat_add N
    have htail_eq : syrFullHarmonicTail u N = ∑' k : ℕ, (1 : ℝ) / (u (k + N + 1) : ℝ) := by
      unfold syrFullHarmonicTail
      refine tsum_congr (fun k => ?_)
      rw [Nat.add_comm N k]
    dsimp only [S_tot]
    linarith [hsplit, htail_eq]
  rw [tendsto_congr heq]
  have htend : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, (1 : ℝ) / (u (m + 1) : ℝ))
      atTop (nhds S_tot) := hs_shift.hasSum.tendsto_sum_nat
  simpa [S_tot] using (tendsto_const_nhds (x := S_tot)).sub htend

/-- **Supercritical Sublevel Occupation Cap, Linear Rearranged Growth, & Cone-Ratio Tail Cap:**
Inside `∑ 1 / u(t) ≤ C`:
1. `0 < H_N(u)` and `H_N(u) → 0` as `N → ∞`;
2. Sublevel occupation: `∀ S` with `∀ k ∈ S, u(N+k+1) ≤ B` (`0 < B`), `|S| ≤ B * H_N(u)`;
3. Linear rearranged growth: `∀ S` nonempty, `∃ k ∈ S, |S| / H_N(u) ≤ u(N+k+1)`, with slope
   diverging past every `M_slope > 0` for large `N`;
4. Cone-ratio tail cap: `∀ η > 0`, `|{k ∈ S : η ≤ 2^{ΔS_{k+1}(N)} / 3^{k+1}}| ≤ η^{-1} exp(V_N)(u(N)+1) H_N(u)`. -/
theorem supercritical_sublevel_occupation_and_linear_rank_growth
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C) :
    ((∀ N : ℕ, 0 < syrFullHarmonicTail u N) ∧
      Tendsto (syrFullHarmonicTail u) atTop (nhds 0)) ∧
    (∀ (N : ℕ) (B : ℝ), 0 < B → ∀ S : Finset ℕ,
      (∀ k ∈ S, (u (N + k + 1) : ℝ) ≤ B) →
      (S.card : ℝ) ≤ B * syrFullHarmonicTail u N) ∧
    (∀ (N : ℕ) (S : Finset ℕ), S.Nonempty →
      ∃ k ∈ S, (S.card : ℝ) / syrFullHarmonicTail u N ≤ (u (N + k + 1) : ℝ)) ∧
    (∀ M_slope : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ S : Finset ℕ, S.Nonempty →
      ∃ k ∈ S, M_slope * (S.card : ℝ) ≤ (u (N + k + 1) : ℝ)) ∧
    (∀ (N : ℕ) (η : ℝ), 0 < η → ∀ S : Finset ℕ,
      (∀ k ∈ S, η ≤ (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1)) →
      (S.card : ℝ) ≤ (1 / η) * Real.exp (syrValleyHarmonicTail u hu N) *
        ((u N : ℝ) + 1) * syrFullHarmonicTail u N) := by
  have hpos_all : ∀ N : ℕ, 0 < syrFullHarmonicTail u N := fun N => syrFullHarmonicTail_pos hu hser N
  have htend : Tendsto (syrFullHarmonicTail u) atTop (nhds 0) :=
    syrFullHarmonicTail_tendsto_zero hu hser
  have hsublevel : ∀ (N : ℕ) (B : ℝ), 0 < B → ∀ S : Finset ℕ,
      (∀ k ∈ S, (u (N + k + 1) : ℝ) ≤ B) → (S.card : ℝ) ≤ B * syrFullHarmonicTail u N := by
    intro N B hB S hS
    have hs := tail_harmonic_summable_of_bound hu hser N
    have hsum_le : ∑ k ∈ S, (1 : ℝ) / (u (N + k + 1) : ℝ) ≤ syrFullHarmonicTail u N :=
      hs.sum_le_tsum S (fun _ _ => by positivity)
    have hlow : (S.card : ℝ) / B ≤ ∑ k ∈ S, (1 : ℝ) / (u (N + k + 1) : ℝ) := by
      calc (S.card : ℝ) / B = ∑ _k ∈ S, (1 : ℝ) / B := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ ∑ k ∈ S, (1 : ℝ) / (u (N + k + 1) : ℝ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have huk_pos : (0 : ℝ) < (u (N + k + 1) : ℝ) := by exact_mod_cast (hu.1 (N + k + 1)).1
            exact one_div_le_one_div_of_le huk_pos (hS k hk)
    rw [mul_comm B]
    exact (div_le_iff₀ hB).mp (hlow.trans hsum_le)
  have hrank : ∀ (N : ℕ) (S : Finset ℕ), S.Nonempty →
      ∃ k ∈ S, (S.card : ℝ) / syrFullHarmonicTail u N ≤ (u (N + k + 1) : ℝ) := by
    intro N S hS
    by_contra hnone
    push Not at hnone
    let B := (S.card : ℝ) / syrFullHarmonicTail u N
    have hB_pos : 0 < B := div_pos (by exact_mod_cast hS.card_pos) (hpos_all N)
    have hs_lt : ∀ k ∈ S, (u (N + k + 1) : ℝ) ≤ B := fun k hk => (hnone k hk).le
    have hbd := hsublevel N B hB_pos S hs_lt
    -- wait: if max is strictly `< B`, pick B' = S.sup' < B instead so strictly smaller!
    let k_max : ℝ := S.sup' hS (fun k => (u (N + k + 1) : ℝ))
    have hk_mem : ∃ k₀ ∈ S, k_max = (u (N + k₀ + 1) : ℝ) := by
      exact S.exists_mem_eq_sup' hS (fun k => (u (N + k + 1) : ℝ))
    rcases hk_mem with ⟨k₀, hk₀, hk₀_eq⟩
    have hkmax_pos : 0 < k_max := by
      rw [hk₀_eq]; exact_mod_cast (hu.1 (N + k₀ + 1)).1
    have hle_kmax : ∀ k ∈ S, (u (N + k + 1) : ℝ) ≤ k_max := fun k hk =>
      Finset.le_sup' (fun k => (u (N + k + 1) : ℝ)) hk
    have hcap := hsublevel N k_max hkmax_pos S hle_kmax
    have hk_lt_B : k_max < B := by
      rw [hk₀_eq]; exact hnone k₀ hk₀
    have hmul_lt : k_max * syrFullHarmonicTail u N < B * syrFullHarmonicTail u N :=
      mul_lt_mul_of_pos_right hk_lt_B (hpos_all N)
    have hB_mul : B * syrFullHarmonicTail u N = (S.card : ℝ) := by
      dsimp [B]; field_simp [(hpos_all N).ne']
    linarith
  refine ⟨⟨hpos_all, htend⟩, hsublevel, hrank, ?_, ?_⟩
  · intro M_slope
    by_cases hM0 : M_slope ≤ 0
    · refine ⟨0, fun N _ S hS => ?_⟩
      obtain ⟨k, hk⟩ := hS
      have hu_nn : (0 : ℝ) ≤ (u (N + k + 1) : ℝ) := Nat.cast_nonneg _
      have hbad : M_slope * (S.card : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hM0 (Nat.cast_nonneg _)
      exact ⟨k, hk, hbad.trans hu_nn⟩
    · have hM_pos : 0 < M_slope := not_le.mp hM0
      have hinv_pos : 0 < 1 / M_slope := by positivity
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend) (1 / M_slope) hinv_pos
      refine ⟨N₀, fun N hN S hS => ?_⟩
      obtain ⟨k, hkS, hk_bd⟩ := hrank N S hS
      have hdist := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_pos (hpos_all N)] at hdist
      have hrec : M_slope ≤ 1 / syrFullHarmonicTail u N := by
        rw [le_div_iff₀ (hpos_all N)]
        have hlt : syrFullHarmonicTail u N < 1 / M_slope := hdist
        have hmul : syrFullHarmonicTail u N * M_slope < 1 := (lt_div_iff₀ hM_pos).mp hlt
        linarith
      have hcard_nn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
      have hm := mul_le_mul_of_nonneg_right hrec hcard_nn
      have hdiv_eq : (1 / syrFullHarmonicTail u N) * (S.card : ℝ) = (S.card : ℝ) / syrFullHarmonicTail u N := by
        ring
      exact ⟨k, hkS, by linarith⟩
  · intro N η hη S hS
    obtain ⟨hs, _, hub, _⟩ :=
      (supercritical_cone_series_sandwich_exit_summability_and_parity_free_abc.1 hu hC hser N)
    have hsum_le :
        ∑ k ∈ S, (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1) ≤
          ∑' k : ℕ, (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1) :=
      hs.sum_le_tsum S (fun _ _ => by positivity)
    have hlow : (S.card : ℝ) * η ≤
        ∑ k ∈ S, (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1) := by
      calc (S.card : ℝ) * η = ∑ _k ∈ S, η := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ S, (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1) :=
            Finset.sum_le_sum hS
    have hcomb := hlow.trans (hsum_le.trans hub)
    have hdiv := (le_div_iff₀ hη).mpr hcomb
    calc (S.card : ℝ)
        ≤ (Real.exp (syrValleyHarmonicTail u hu N) * ((u N : ℝ) + 1) * syrFullHarmonicTail u N) / η :=
          hdiv
      _ = (1 / η) * Real.exp (syrValleyHarmonicTail u hu N) * ((u N : ℝ) + 1) * syrFullHarmonicTail u N := by
          ring

/-! ## 2. Exact `1`-Valley Tandem-Climb Cancellation & `EffectiveABC` Radical Collapse -/

private lemma pure_climb_linear_step {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N K₁ : ℕ)
    (hclimb : ∀ j : ℕ, j < K₁ → syrExp u hu (N + j) = 1) :
    2 ^ K₁ * (u (N + K₁) + 1) = 3 ^ K₁ * (u N + 1) := by
  induction K₁ with
  | zero => simp
  | succ k ih =>
      have hk_prev : ∀ j : ℕ, j < k → syrExp u hu (N + j) = 1 := fun j hj => hclimb j (by omega)
      have ih' := ih hk_prev
      have hlast : syrExp u hu (N + k) = 1 := hclimb k (by omega)
      have hspec := (hu.2.2 (N + k)).choose_spec.2
      change 2 ^ syrExp u hu (N + k) * u (N + k + 1) = 3 * u (N + k) + 1 at hspec
      rw [hlast, pow_one] at hspec
      have hstep : 2 * (u (N + (k + 1)) + 1) = 3 * (u (N + k) + 1) := by
        rw [show N + (k + 1) = N + k + 1 by omega]
        omega
      calc 2 ^ (k + 1) * (u (N + (k + 1)) + 1)
          = 2 ^ k * (2 * (u (N + (k + 1)) + 1)) := by rw [pow_succ, mul_assoc]
        _ = 2 ^ k * (3 * (u (N + k) + 1)) := by rw [hstep]
        _ = 3 * (2 ^ k * (u (N + k) + 1)) := by ring
        _ = 3 * (3 ^ k * (u N + 1)) := by rw [ih']
        _ = 3 ^ (k + 1) * (u N + 1) := by rw [pow_succ]; ring

/-- **Exact `1`-Valley Tandem-Climb Identity & `EffectiveABC` Repulsion:**
Across any `K₁`-climb `u(N) + 1 = 2^{K₁ + 1} m₀`, `1`-valley drop `a ≥ 2`, and `K₂`-climb
`u(N + K₁ + 1) + 1 = 2^{K₂ + 1} m₁`:
1. (`0` Premises) `u(N + K₁) + 1 = 2 * 3^{K₁} m₀` and
   `3^{K₁ + 1} m₀ + (2^{a - 1} - 1) = 2^{a + K₂} m₁` with `m₀` odd, `2^{a-1} - 1 ≥ 1` odd, `1 ≤ m₁`.
2. Under `EffectiveABCHypothesis`, `2^{a + K₂} ≤ K_ε (6 * radNat m₀ * radNat (2^{a-1} - 1))^{1+ε} * m₁^ε`. -/
theorem tandem_climb_exact_diophantine_cancellation_and_effective_abc_repulsion :
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N K₁ K₂ m₀ m₁ : ℕ),
      u N + 1 = 2 ^ (K₁ + 1) * m₀ →
      (∀ j : ℕ, j < K₁ → syrExp u hu (N + j) = 1) →
      2 ≤ syrExp u hu (N + K₁) →
      u (N + K₁ + 1) + 1 = 2 ^ (K₂ + 1) * m₁ →
      let a := syrExp u hu (N + K₁)
      u (N + K₁) + 1 = 2 * 3 ^ K₁ * m₀ ∧
      3 ^ (K₁ + 1) * m₀ + (2 ^ (a - 1) - 1) = 2 ^ (a + K₂) * m₁ ∧
      1 ≤ m₀ ∧ m₀ % 2 = 1 ∧ 1 ≤ m₁ ∧ 1 ≤ 2 ^ (a - 1) - 1 ∧ (2 ^ (a - 1) - 1) % 2 = 1) ∧
    (EffectiveABCHypothesis → ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
      (N K₁ K₂ m₀ m₁ : ℕ),
      u N + 1 = 2 ^ (K₁ + 1) * m₀ →
      (∀ j : ℕ, j < K₁ → syrExp u hu (N + j) = 1) →
      2 ≤ syrExp u hu (N + K₁) →
      u (N + K₁ + 1) + 1 = 2 ^ (K₂ + 1) * m₁ →
      ∀ {ε : ℝ}, 0 < ε → ∃ K_ε : ℝ, 0 < K_ε ∧
        let a := syrExp u hu (N + K₁)
        (2 : ℝ) ^ (a + K₂) ≤
          K_ε * ((6 * (radNat m₀ : ℝ) * (radNat (2 ^ (a - 1) - 1) : ℝ)) ^ (1 + ε)) *
            ((m₁ : ℝ) ^ ε)) := by
  have hpart1 :
      ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N K₁ K₂ m₀ m₁ : ℕ),
        u N + 1 = 2 ^ (K₁ + 1) * m₀ →
        (∀ j : ℕ, j < K₁ → syrExp u hu (N + j) = 1) →
        2 ≤ syrExp u hu (N + K₁) →
        u (N + K₁ + 1) + 1 = 2 ^ (K₂ + 1) * m₁ →
        let a := syrExp u hu (N + K₁)
        u (N + K₁) + 1 = 2 * 3 ^ K₁ * m₀ ∧
        3 ^ (K₁ + 1) * m₀ + (2 ^ (a - 1) - 1) = 2 ^ (a + K₂) * m₁ ∧
        1 ≤ m₀ ∧ m₀ % 2 = 1 ∧ 1 ≤ m₁ ∧ 1 ≤ 2 ^ (a - 1) - 1 ∧ (2 ^ (a - 1) - 1) % 2 = 1 := by
    intro u hu N K₁ K₂ m₀ m₁ hm₀ hclimb ha hm₁
    let a := syrExp u hu (N + K₁)
    have ha_val : 2 ≤ a := ha
    have hm₀_pos : 1 ≤ m₀ := by
      have hu1 := (hu.1 N).1
      have h0 : 0 < 2 ^ (K₁ + 1) * m₀ := by omega
      exact Nat.pos_of_mul_pos_left h0
    have hm₁_pos : 1 ≤ m₁ := by
      have hu1 := (hu.1 (N + K₁ + 1)).1
      have h0 : 0 < 2 ^ (K₂ + 1) * m₁ := by omega
      exact Nat.pos_of_mul_pos_left h0
    have hpow_step := pure_climb_linear_step hu N K₁ hclimb
    rw [hm₀] at hpow_step
    have hpow_eq : 2 ^ K₁ * (u (N + K₁) + 1) = 2 ^ K₁ * (2 * 3 ^ K₁ * m₀) := by
      calc 2 ^ K₁ * (u (N + K₁) + 1) = 3 ^ K₁ * (2 ^ (K₁ + 1) * m₀) := hpow_step
        _ = 2 ^ K₁ * (2 * 3 ^ K₁ * m₀) := by rw [pow_succ']; ring
    have huNK₁ : u (N + K₁) + 1 = 2 * 3 ^ K₁ * m₀ :=
      Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hpow_eq
    have hstep_a : 2 ^ a * u (N + K₁ + 1) = 3 * u (N + K₁) + 1 := (hu.2.2 (N + K₁)).choose_spec.2
    have h2am1_ge2 : 2 ≤ 2 ^ (a - 1) :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    have h2a_split : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have h2K_split : 2 ^ (a - 1) * 2 ^ (K₂ + 1) = 2 ^ (a + K₂) := by
      rw [← pow_add]; congr 1; omega
    have h2_lhs : 2 * (3 ^ (K₁ + 1) * m₀ - 1) = 3 * u (N + K₁) + 1 := by
      have : 3 * (u (N + K₁) + 1) = 2 * (3 ^ (K₁ + 1) * m₀) := by
        rw [huNK₁, pow_succ']; ring
      have hge1 : 1 ≤ 3 ^ (K₁ + 1) * m₀ := Nat.mul_pos (Nat.pow_pos (by decide)) hm₀_pos
      omega
    have h2_rhs : 2 ^ a * u (N + K₁ + 1) = 2 * (2 ^ (a + K₂) * m₁ - 2 ^ (a - 1)) := by
      have ha_eq1 : 2 ^ a * (u (N + K₁ + 1) + 1) = 2 * (2 ^ (a + K₂) * m₁) := by
        rw [hm₁, h2a_split, mul_assoc, ← mul_assoc (2 ^ (a - 1)), h2K_split]
      have ha_eq2 : 2 * (2 ^ (a - 1) * u (N + K₁ + 1) + 2 ^ (a - 1)) = 2 * (2 ^ (a + K₂) * m₁) := by
        calc 2 * (2 ^ (a - 1) * u (N + K₁ + 1) + 2 ^ (a - 1))
            = 2 * 2 ^ (a - 1) * (u (N + K₁ + 1) + 1) := by ring
          _ = 2 ^ a * (u (N + K₁ + 1) + 1) := by rw [← h2a_split]
          _ = 2 * (2 ^ (a + K₂) * m₁) := ha_eq1
      have ha_sub : 2 ^ (a - 1) * u (N + K₁ + 1) = 2 ^ (a + K₂) * m₁ - 2 ^ (a - 1) := by
        have := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ha_eq2
        omega
      rw [h2a_split, mul_assoc, ha_sub]
    have heq_sub : 3 ^ (K₁ + 1) * m₀ - 1 = 2 ^ (a + K₂) * m₁ - 2 ^ (a - 1) := by
      omega
    have hge1_L : 1 ≤ 3 ^ (K₁ + 1) * m₀ := Nat.mul_pos (Nat.pow_pos (by decide)) hm₀_pos
    have hge_powR : 2 ^ (a - 1) ≤ 2 ^ (a + K₂) * m₁ :=
      (Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.le_mul_of_pos_right _ hm₁_pos)
    have hcancel_eq : 3 ^ (K₁ + 1) * m₀ + (2 ^ (a - 1) - 1) = 2 ^ (a + K₂) * m₁ := by
      omega
    have h2am1_ev : 2 ^ (a - 1) % 2 = 0 := by
      have : 2 ∣ 2 ^ (a - 1) := dvd_pow_self 2 (by omega)
      omega
    have hB_odd : (2 ^ (a - 1) - 1) % 2 = 1 := by omega
    have hR_ev : (2 ^ (a + K₂) * m₁) % 2 = 0 := by
      have : 2 ∣ 2 ^ (a + K₂) := dvd_pow_self 2 (by omega)
      have : 2 ∣ 2 ^ (a + K₂) * m₁ := dvd_mul_of_dvd_left this _
      omega
    have h3m_odd : (3 ^ (K₁ + 1) * m₀) % 2 = 1 := by omega
    have h3_odd : 3 ^ (K₁ + 1) % 2 = 1 := by
      clear hcancel_eq h3m_odd
      induction K₁ + 1 with
      | zero => norm_num
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
    have hm₀_odd : m₀ % 2 = 1 := by
      rw [Nat.mul_mod, h3_odd, one_mul, Nat.mod_mod] at h3m_odd
      exact h3m_odd
    have hB1_out : 1 ≤ 2 ^ (syrExp u hu (N + K₁) - 1) - 1 := by
      have : 2 ≤ 2 ^ (syrExp u hu (N + K₁) - 1) := h2am1_ge2
      omega
    exact ⟨huNK₁, hcancel_eq, hm₀_pos, hm₀_odd, hm₁_pos, hB1_out, hB_odd⟩
  refine ⟨hpart1, fun habc u hu N K₁ K₂ m₀ m₁ hm₀ hclimb ha hm₁ ε hε => ?_⟩
  obtain ⟨K_ε, hKε, hbound⟩ := habc ε hε
  obtain ⟨_, hcancel, hm₀1, _, hm₁1, hB1, hB_odd⟩ :=
    hpart1 hu N K₁ K₂ m₀ m₁ hm₀ hclimb ha hm₁
  let a := syrExp u hu (N + K₁)
  let A := 3 ^ (K₁ + 1) * m₀
  let B := 2 ^ (a - 1) - 1
  let C_rhs := 2 ^ (a + K₂) * m₁
  have hraw : A + B = C_rhs := hcancel
  have hA1 : 1 ≤ A := Nat.mul_pos (Nat.pow_pos (by decide)) hm₀1
  let g := Nat.gcd A B
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left B hA1
  have hga : g ∣ A := Nat.gcd_dvd_left A B
  have hgb : g ∣ B := Nat.gcd_dvd_right A B
  have hgc : g ∣ C_rhs := hraw ▸ dvd_add hga hgb
  have hg_odd : ¬ (2 ∣ g) := by
    intro h2
    have h2B : 2 ∣ B := h2.trans hgb
    have hBeven : B % 2 = 0 := Nat.mod_eq_zero_of_dvd h2B
    dsimp only [B, a] at hBeven
    omega
  have hgcop2 : Nat.Coprime g (2 ^ (a + K₂)) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hg_odd |>.symm.pow_right (a + K₂)
  have hgm₁ : g ∣ m₁ := hgcop2.dvd_of_dvd_mul_left hgc
  let a' := A / g
  let b' := B / g
  let m₁' := m₁ / g
  let c' := 2 ^ (a + K₂) * m₁'
  have ha'_eq : g * a' = A := Nat.mul_div_cancel' hga
  have hb'_eq : g * b' = B := Nat.mul_div_cancel' hgb
  have hm₁'_eq : g * m₁' = m₁ := Nat.mul_div_cancel' hgm₁
  have hc'_eq : g * c' = C_rhs := by
    calc g * c' = 2 ^ (a + K₂) * (g * m₁') := by dsimp [c']; ring
      _ = 2 ^ (a + K₂) * m₁ := by rw [hm₁'_eq]
  have ha'1 : 1 ≤ a' := Nat.div_pos (Nat.gcd_le_left B hA1) hg1
  have hb'1 : 1 ≤ b' := Nat.div_pos (Nat.gcd_le_right A hB1) hg1
  have hm₁'1 : 1 ≤ m₁' := Nat.div_pos (Nat.le_of_dvd hm₁1 hgm₁) hg1
  have hm₁'_le : m₁' ≤ m₁ := Nat.div_le_self m₁ g
  have hsum' : a' + b' = c' := by
    have : g * (a' + b') = g * c' := by rw [mul_add, ha'_eq, hb'_eq, hc'_eq, hraw]
    exact Nat.eq_of_mul_eq_mul_left hg1 this
  have hcop' : a'.Coprime b' := Nat.coprime_div_gcd_div_gcd hg1
  have habc_bd := hbound a' b' c' ha'1 hb'1 hsum' hcop'
  have hrad_le : radNat (a' * b' * c') ≤ 6 * radNat m₀ * radNat B * m₁' := by
    have ha'd : a' ∣ A := ⟨g, by rw [mul_comm]; exact ha'_eq.symm⟩
    have hb'd : b' ∣ B := ⟨g, by rw [mul_comm]; exact hb'_eq.symm⟩
    have hc'd : c' = 2 ^ (a + K₂) * m₁' := rfl
    have hprod : a' * b' * c' ∣ (3 ^ (K₁ + 1) * 2 ^ (a + K₂)) * m₀ * B * m₁' := by
      have h1 : a' * b' * c' ∣ A * B * c' := mul_dvd_mul (mul_dvd_mul ha'd hb'd) dvd_rfl
      have hre : A * B * c' = (3 ^ (K₁ + 1) * 2 ^ (a + K₂)) * m₀ * B * m₁' := by
        dsimp [A, c']; ring
      rwa [hre] at h1
    have hnz : (3 ^ (K₁ + 1) * 2 ^ (a + K₂)) * m₀ * B * m₁' ≠ 0 := by positivity
    calc radNat (a' * b' * c')
        ≤ radNat ((3 ^ (K₁ + 1) * 2 ^ (a + K₂)) * m₀ * B * m₁') :=
          radNat_mono_of_dvd_local hnz hprod
      _ ≤ radNat ((3 ^ (K₁ + 1) * 2 ^ (a + K₂)) * m₀ * B) * radNat m₁' :=
          radNat_mul_le_local _ _
      _ ≤ (radNat ((3 ^ (K₁ + 1) * 2 ^ (a + K₂)) * m₀) * radNat B) * m₁' :=
          Nat.mul_le_mul (radNat_mul_le_local _ _) (radNat_le_self_local hm₁'1)
      _ ≤ ((radNat (3 ^ (K₁ + 1) * 2 ^ (a + K₂)) * radNat m₀) * radNat B) * m₁' :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (radNat_mul_le_local _ _))
      _ ≤ ((6 * radNat m₀) * radNat B) * m₁' :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (radNat_two_three_pow_le (K₁ + 1) (a + K₂))))
  have hrad_r : (radNat (a' * b' * c') : ℝ) ≤
      (6 * (radNat m₀ : ℝ) * (radNat B : ℝ)) * (m₁' : ℝ) := by
    exact_mod_cast hrad_le
  have hexp_pos : (0 : ℝ) ≤ 1 + ε := by linarith
  have hm₁'_posR : (0 : ℝ) < (m₁' : ℝ) := by exact_mod_cast hm₁'1
  have hm₁_rpow : (m₁' : ℝ) ^ (1 + ε) = (m₁' : ℝ) * (m₁' : ℝ) ^ ε := by
    rw [Real.rpow_add hm₁'_posR, Real.rpow_one]
  have hrad_pow :
      (radNat (a' * b' * c') : ℝ) ^ (1 + ε) ≤
        ((6 * (radNat m₀ : ℝ) * (radNat B : ℝ)) ^ (1 + ε)) * ((m₁' : ℝ) * (m₁' : ℝ) ^ ε) := by
    calc (radNat (a' * b' * c') : ℝ) ^ (1 + ε)
        ≤ ((6 * (radNat m₀ : ℝ) * (radNat B : ℝ)) * (m₁' : ℝ)) ^ (1 + ε) :=
          Real.rpow_le_rpow (by positivity) hrad_r hexp_pos
      _ = ((6 * (radNat m₀ : ℝ) * (radNat B : ℝ)) ^ (1 + ε)) * (m₁' : ℝ) ^ (1 + ε) :=
          Real.mul_rpow (by positivity) hm₁'_posR.le
      _ = ((6 * (radNat m₀ : ℝ) * (radNat B : ℝ)) ^ (1 + ε)) * ((m₁' : ℝ) * (m₁' : ℝ) ^ ε) := by
          rw [hm₁_rpow]
  have hc'_r : (c' : ℝ) = (2 : ℝ) ^ (a + K₂) * (m₁' : ℝ) := by
    dsimp [c']; push_cast; rfl
  have hmain_mul :
      (2 : ℝ) ^ (a + K₂) * (m₁' : ℝ) ≤
        (K_ε * ((6 * (radNat m₀ : ℝ) * (radNat B : ℝ)) ^ (1 + ε)) * (m₁' : ℝ) ^ ε) * (m₁' : ℝ) := by
    calc (2 : ℝ) ^ (a + K₂) * (m₁' : ℝ) = (c' : ℝ) := hc'_r.symm
      _ ≤ K_ε * (radNat (a' * b' * c') : ℝ) ^ (1 + ε) := habc_bd
      _ ≤ K_ε * (((6 * (radNat m₀ : ℝ) * (radNat B : ℝ)) ^ (1 + ε)) * ((m₁' : ℝ) * (m₁' : ℝ) ^ ε)) :=
          mul_le_mul_of_nonneg_left hrad_pow hKε.le
      _ = (K_ε * ((6 * (radNat m₀ : ℝ) * (radNat B : ℝ)) ^ (1 + ε)) * (m₁' : ℝ) ^ ε) * (m₁' : ℝ) := by
          ring
  have hcanc := le_of_mul_le_mul_right hmain_mul hm₁'_posR
  have hm₁_eps : (m₁' : ℝ) ^ ε ≤ (m₁ : ℝ) ^ ε :=
    Real.rpow_le_rpow hm₁'_posR.le (by exact_mod_cast hm₁'_le) hε.le
  refine ⟨K_ε, hKε, ?_⟩
  calc (2 : ℝ) ^ (a + K₂)
      ≤ K_ε * ((6 * (radNat m₀ : ℝ) * (radNat B : ℝ)) ^ (1 + ε)) * (m₁' : ℝ) ^ ε := hcanc
    _ ≤ K_ε * ((6 * (radNat m₀ : ℝ) * (radNat B : ℝ)) ^ (1 + ε)) * (m₁ : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left hm₁_eps (by positivity)

/-- **Principal Declaration `#453`:**
Supercritical sublevel occupation cap, linear rearranged rank growth (`1 / H_N(u) → +∞`),
arbitrary-threshold cone-ratio tail cap, and `0`-premise `1`-valley tandem-climb cancellation
`3^{K₁ + 1} m₀ + (2^{a - 1} - 1) = 2^{a + K₂} m₁` with `EffectiveABC` radical collapse. -/
theorem supercritical_sublevel_linear_rank_growth_and_tandem_climb_abc_repulsion :
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ}, 0 < C →
      (∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C) →
      ((∀ N : ℕ, 0 < syrFullHarmonicTail u N) ∧
        Tendsto (syrFullHarmonicTail u) atTop (nhds 0)) ∧
      (∀ (N : ℕ) (B : ℝ), 0 < B → ∀ S : Finset ℕ,
        (∀ k ∈ S, (u (N + k + 1) : ℝ) ≤ B) →
        (S.card : ℝ) ≤ B * syrFullHarmonicTail u N) ∧
      (∀ (N : ℕ) (S : Finset ℕ), S.Nonempty →
        ∃ k ∈ S, (S.card : ℝ) / syrFullHarmonicTail u N ≤ (u (N + k + 1) : ℝ)) ∧
      (∀ M_slope : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ S : Finset ℕ, S.Nonempty →
        ∃ k ∈ S, M_slope * (S.card : ℝ) ≤ (u (N + k + 1) : ℝ)) ∧
      (∀ (N : ℕ) (η : ℝ), 0 < η → ∀ S : Finset ℕ,
        (∀ k ∈ S, η ≤ (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1)) →
        (S.card : ℝ) ≤ (1 / η) * Real.exp (syrValleyHarmonicTail u hu N) *
          ((u N : ℝ) + 1) * syrFullHarmonicTail u N)) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N K₁ K₂ m₀ m₁ : ℕ),
      u N + 1 = 2 ^ (K₁ + 1) * m₀ →
      (∀ j : ℕ, j < K₁ → syrExp u hu (N + j) = 1) →
      2 ≤ syrExp u hu (N + K₁) →
      u (N + K₁ + 1) + 1 = 2 ^ (K₂ + 1) * m₁ →
      let a := syrExp u hu (N + K₁)
      u (N + K₁) + 1 = 2 * 3 ^ K₁ * m₀ ∧
      3 ^ (K₁ + 1) * m₀ + (2 ^ (a - 1) - 1) = 2 ^ (a + K₂) * m₁ ∧
      1 ≤ m₀ ∧ m₀ % 2 = 1 ∧ 1 ≤ m₁ ∧ 1 ≤ 2 ^ (a - 1) - 1 ∧ (2 ^ (a - 1) - 1) % 2 = 1) ∧
    (EffectiveABCHypothesis → ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
      (N K₁ K₂ m₀ m₁ : ℕ),
      u N + 1 = 2 ^ (K₁ + 1) * m₀ →
      (∀ j : ℕ, j < K₁ → syrExp u hu (N + j) = 1) →
      2 ≤ syrExp u hu (N + K₁) →
      u (N + K₁ + 1) + 1 = 2 ^ (K₂ + 1) * m₁ →
      ∀ {ε : ℝ}, 0 < ε → ∃ K_ε : ℝ, 0 < K_ε ∧
        let a := syrExp u hu (N + K₁)
        (2 : ℝ) ^ (a + K₂) ≤
          K_ε * ((6 * (radNat m₀ : ℝ) * (radNat (2 ^ (a - 1) - 1) : ℝ)) ^ (1 + ε)) *
            ((m₁ : ℝ) ^ ε)) :=
  ⟨fun {_u} hu {_C} hC hser => supercritical_sublevel_occupation_and_linear_rank_growth hu hC hser,
   tandem_climb_exact_diophantine_cancellation_and_effective_abc_repulsion.1,
   tandem_climb_exact_diophantine_cancellation_and_effective_abc_repulsion.2⟩

end CollatzAnalytic.SupercriticalLinearRankGrowthAndTandemClimbABCCore

-- APAF Bioinformatics | SupercriticalLinearRankGrowthAndTandemClimbABCCore.lean | Approved | 2026-12-16
