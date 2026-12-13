/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
import CollatzAnalytic.KirchhoffCriticalBetaOneAndValleyRemainderCore

/-!
# Critical `β = 1` Exponential Ratio Series, Superlinear Surplus, & Peak Excess Series (`Track 45B` Part 2)

Upgrades `KirchhoffCriticalBetaOneAndValleyRemainderCore` (`3^N / 2^(S_N) → +∞`) along any
non-periodic Syracuse orbit `u` with convergent harmonic reciprocal series `∑ 1/u_t ≤ C`:

1. **`syr_exponential_ratio_summable_of_harmonic`:**
   From `2^(S_N) (u_N + 1) / 3^N < α`, proves `∀ N, ∑ t ∈ Icc 1 N, 2^(S_t) / 3^t ≤ α * C`
   and full summability `Summable (fun t => (2 : ℝ)^S_t / (3 : ℝ)^t)`.
2. **`syr_superlinear_surplus_of_summable_ratio`:**
   Deduces infinitely often superlinear `3^N / 2^(S_N)` surplus:
   `∀ ε > 0, ∀ M₀, ∃ N ≥ M₀, (N : ℝ) * (2^(S_N) / 3^N) < ε`.
3. **`syr_exact_peak_excess_series`:**
   Proves infinitely many peaks `2 ≤ syrExp u hu k` and the exact convergent infinite peak-excess
   series `HasSum (fun k => 2^(S(N + k) - S N) * (2^(a(N + k)) - 2) / 3^(k + 1)) (E N)`.
-/

namespace CollatzAnalytic.CriticalBetaOneSeriesAndPeakExcessCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore
open CollatzAnalytic.SyracuseAntichainPowerDecayRefutationCore
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.KirchhoffCriticalBetaOneAndValleyRemainderCore

/-! ## 1. Exponential Ratio Series Convergence & Superlinear Surplus -/

/-- **Exponential Ratio Series Bound (`Track 45B`):**
For any non-periodic Syracuse orbit `u` with `∑_{t=1}^N 1/u_t ≤ C`, the partial sums of
`2^(S_t) / 3^t` stay uniformly bounded by `α * C`, yielding full summability. -/
theorem syr_exponential_ratio_summable_of_harmonic
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) :
    let S : ℕ → ℕ := fun N => ∑ t ∈ Finset.range N, syrExp u hu t
    let α := syrArchimedeanLimit u hu
    (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (2 : ℝ) ^ S t / (3 : ℝ) ^ t ≤ α * C) ∧
    (∀ N : ℕ, ∑ t ∈ Finset.range N, (2 : ℝ) ^ S t / (3 : ℝ) ^ t ≤ 1 + α * C) ∧
    Summable (fun t : ℕ => (2 : ℝ) ^ S t / (3 : ℝ) ^ t) := by
  intro S α
  have hboot := harmonic_convergent_remainder_bootstrap_and_peak_series hu hC hser
  have harc := harmonic_convergence_forces_archimedean_limit_and_real_3x_minus_1_remainder hu hC hser
  have hα_pos : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg _) harc.1
  have hpt : ∀ t : ℕ, (2 : ℝ) ^ S t / (3 : ℝ) ^ t ≤ α * ((1 : ℝ) / (u t : ℝ)) := fun t => by
    have hB := (hboot.2.2.2.2.1 t).2
    have hu_pos : (0 : ℝ) < (u t : ℝ) := by exact_mod_cast (hu.1 t).1
    have hdiv_lt : (2 : ℝ) ^ S t * (u t : ℝ) / (3 : ℝ) ^ t < α := by
      have h1 : (2 : ℝ) ^ S t * (u t : ℝ) / (3 : ℝ) ^ t < (2 : ℝ) ^ S t * ((u t : ℝ) + 1) / (3 : ℝ) ^ t := by
        gcongr; linarith
      exact h1.trans hB
    have hmul : (2 : ℝ) ^ S t * (u t : ℝ) < α * (3 : ℝ) ^ t := (div_lt_iff₀ (by positivity)).mp hdiv_lt
    have hdiv2 : (2 : ℝ) ^ S t / (3 : ℝ) ^ t < α / (u t : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hu_pos]; linarith only [hmul]
    linarith only [hdiv2, show α / (u t : ℝ) = α * ((1 : ℝ) / (u t : ℝ)) by ring]
  have hIcc : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (2 : ℝ) ^ S t / (3 : ℝ) ^ t ≤ α * C := fun N => by
    calc ∑ t ∈ Finset.Icc 1 N, (2 : ℝ) ^ S t / (3 : ℝ) ^ t
        ≤ ∑ t ∈ Finset.Icc 1 N, α * ((1 : ℝ) / (u t : ℝ)) := Finset.sum_le_sum fun t _ => hpt t
      _ = α * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ α * C := mul_le_mul_of_nonneg_left (hser N) hα_pos.le
  have hrange : ∀ N : ℕ, ∑ t ∈ Finset.range N, (2 : ℝ) ^ S t / (3 : ℝ) ^ t ≤ 1 + α * C := fun N => by
    rcases Nat.eq_zero_or_pos N with rfl | hN1
    · simp; positivity
    · have hsplit : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
        ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h0 : (2 : ℝ) ^ S 0 / (3 : ℝ) ^ 0 = 1 := by simp [S]
      linarith only [h0, hIcc (N - 1)]
  have hsum : Summable (fun t : ℕ => (2 : ℝ) ^ S t / (3 : ℝ) ^ t) :=
    summable_of_sum_range_le (fun t => by positivity) hrange
  exact ⟨hIcc, hrange, hsum⟩

private lemma cbos_dyadic_harmonic_tail (M : ℕ) (hM : 1 ≤ M) : ∀ m : ℕ,
    (m : ℝ) / 2 ≤ ∑ t ∈ Finset.Icc M (2 ^ m * M), (1 : ℝ) / (t : ℝ)
  | 0 => by simp
  | m + 1 => by
      have ih := cbos_dyadic_harmonic_tail M hM m
      let A := 2 ^ m * M
      have hA1 : 1 ≤ A := Nat.mul_pos (pow_pos (by decide) m) hM
      have hsub : Finset.Icc M (2 ^ (m + 1) * M) =
          Finset.Icc M A ∪ Finset.Icc (A + 1) (2 * A) := by
        ext t; simp only [Finset.mem_union, Finset.mem_Icc, A]
        have h2pow : 2 ^ (m + 1) * M = 2 * (2 ^ m * M) := by rw [pow_succ']; ring
        have hMA : M ≤ 2 ^ m * M := Nat.le_mul_of_pos_left M (pow_pos (by decide) m)
        omega
      have hdisj : Disjoint (Finset.Icc M A) (Finset.Icc (A + 1) (2 * A)) := by
        rw [Finset.disjoint_left]; intro t ht1 ht2
        rw [Finset.mem_Icc] at ht1 ht2; omega
      have hoct : (1 / 2 : ℝ) ≤ ∑ t ∈ Finset.Icc (A + 1) (2 * A), (1 : ℝ) / (t : ℝ) := by
        have ht_lb : ∀ t ∈ Finset.Icc (A + 1) (2 * A), (1 : ℝ) / ((2 * A : ℕ) : ℝ) ≤ (1 : ℝ) / (t : ℝ) := fun t ht => by
          rw [Finset.mem_Icc] at ht
          exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < t)) (by exact_mod_cast ht.2)
        have hcard : (Finset.Icc (A + 1) (2 * A)).card = A := by simp; omega
        calc (1 / 2 : ℝ) = (A : ℝ) * ((1 : ℝ) / ((2 * A : ℕ) : ℝ)) := by
              have hAr : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA1
              push_cast; field_simp [hAr.ne']
          _ = ∑ _t ∈ Finset.Icc (A + 1) (2 * A), (1 : ℝ) / ((2 * A : ℕ) : ℝ) := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]
          _ ≤ ∑ t ∈ Finset.Icc (A + 1) (2 * A), (1 : ℝ) / (t : ℝ) := Finset.sum_le_sum ht_lb
      rw [hsub, Finset.sum_union hdisj]
      push_cast; linarith only [ih, hoct]

/-- **Superlinear `3^N / 2^(S_N)` Surplus (`Track 45B`):**
From bounded partial sums of `2^(S_t) / 3^t`, proves infinitely often `N · 2^(S_N) / 3^N < ε`. -/
theorem syr_superlinear_surplus_of_summable_ratio
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) :
    let S : ℕ → ℕ := fun N => ∑ t ∈ Finset.range N, syrExp u hu t
    ∀ ε : ℝ, 0 < ε → ∀ M₀ : ℕ, ∃ N : ℕ, M₀ ≤ N ∧
      (N : ℝ) * ((2 : ℝ) ^ S N / (3 : ℝ) ^ N) < ε := by
  intro S ε hε M₀
  obtain ⟨hIcc, _, _⟩ := syr_exponential_ratio_summable_of_harmonic hu hC hser
  have harc := harmonic_convergence_forces_archimedean_limit_and_real_3x_minus_1_remainder hu hC hser
  have hα_nn : 0 ≤ syrArchimedeanLimit u hu := le_trans (Nat.cast_nonneg _) harc.1.le
  let K : ℝ := syrArchimedeanLimit u hu * C + 1
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let M_nat : ℕ := max 1 M₀
  let m : ℕ := Nat.ceil (2 * K / ε) + 1
  let N_hi : ℕ := 2 ^ m * M_nat
  by_contra hnone
  push Not at hnone
  have hterm : ∀ t ∈ Finset.Icc M_nat N_hi, ε / (t : ℝ) ≤ (2 : ℝ) ^ S t / (3 : ℝ) ^ t := fun t ht => by
    rw [Finset.mem_Icc] at ht
    have hM0 : M₀ ≤ t := le_trans (le_max_right 1 M₀) ht.1
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    exact (div_le_iff₀ ht_pos).mpr (by linarith only [hnone t hM0])
  have hharm_lb : ε * ((m : ℝ) / 2) ≤ syrArchimedeanLimit u hu * C := by
    calc ε * ((m : ℝ) / 2) ≤ ε * ∑ t ∈ Finset.Icc M_nat N_hi, (1 : ℝ) / (t : ℝ) :=
          mul_le_mul_of_nonneg_left (cbos_dyadic_harmonic_tail M_nat (le_max_left 1 M₀) m) hε.le
      _ = ∑ t ∈ Finset.Icc M_nat N_hi, ε / (t : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      _ ≤ ∑ t ∈ Finset.Icc M_nat N_hi, (2 : ℝ) ^ S t / (3 : ℝ) ^ t := Finset.sum_le_sum hterm
      _ ≤ ∑ t ∈ Finset.Icc 1 N_hi, (2 : ℝ) ^ S t / (3 : ℝ) ^ t := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun _ _ _ => by positivity)
          rw [Finset.mem_Icc] at ht ⊢; exact ⟨le_trans (le_max_left 1 M₀) ht.1, ht.2⟩
      _ ≤ syrArchimedeanLimit u hu * C := hIcc N_hi
  have hm_gt : 2 * K / ε < (m : ℝ) := by
    have hc := Nat.le_ceil (2 * K / ε)
    have h1 : (Nat.ceil (2 * K / ε) : ℝ) < (m : ℝ) := by exact_mod_cast (by dsimp [m]; omega)
    linarith only [hc, h1]
  have hmul_K : K < ε * ((m : ℝ) / 2) := by
    have h1 := (div_lt_iff₀ hε).mp hm_gt
    linarith only [h1]
  dsimp [K] at hmul_K
  linarith only [hmul_K, hharm_lb]

/-! ## 2. Exact Convergent Peak-Excess Series & Infinitely Many Peaks -/

private lemma cbos_hf_tsum_eval
    (f g : ℕ → ℝ) (α B0 u0 : ℝ) (hf_sum : Summable f)
    (hfg : ∀ t : ℕ, f t = (1 / 3 : ℝ) * g t)
    (hB0 : B0 = u0 + 1)
    (hα_ser : α = u0 + 1 + 1 / 3 * ∑' t : ℕ, g t) :
    ∑' t : ℕ, f t = α - B0 := by
  have hg_sum : Summable g := by
    have h3f : g = fun t => 3 * f t := by ext t; rw [hfg t]; ring
    rw [h3f]; exact hf_sum.mul_left 3
  have hf_eq : f = fun t => (1 / 3 : ℝ) * g t := funext hfg
  have hmul : ∑' t : ℕ, (1 / 3 : ℝ) * g t = (1 / 3 : ℝ) * ∑' t : ℕ, g t :=
    hg_sum.tsum_mul_left (1 / 3 : ℝ)
  rw [hf_eq, hmul, hB0]
  linarith only [hα_ser]

private lemma cbos_hf_hasSum_tail
    (u a S : ℕ → ℕ) (α : ℝ) (B : ℕ → ℝ)
    (ha1 : ∀ t : ℕ, 1 ≤ a t)
    (hB0 : B 0 = (u 0 : ℝ) + 1)
    (hf_eq : ∀ t : ℕ, (2 : ℝ) ^ S t * ((2 : ℝ) ^ a t - 2) / (3 : ℝ) ^ (t + 1) = B (t + 1) - B t)
    (hB_ub : ∀ K : ℕ, B K < α)
    (hα_ser : α = (u 0 : ℝ) + 1 +
      1 / 3 * ∑' t : ℕ, (2 : ℝ) ^ S t * ((2 : ℝ) ^ a t - 2) / (3 : ℝ) ^ t) :
    ∀ N : ℕ, HasSum (fun k : ℕ =>
      (2 : ℝ) ^ S (N + k) * ((2 : ℝ) ^ a (N + k) - 2) / (3 : ℝ) ^ (N + k + 1)) (α - B N) := by
  let f : ℕ → ℝ := fun t => (2 : ℝ) ^ S t * ((2 : ℝ) ^ a t - 2) / (3 : ℝ) ^ (t + 1)
  let g : ℕ → ℝ := fun t => (2 : ℝ) ^ S t * ((2 : ℝ) ^ a t - 2) / (3 : ℝ) ^ t
  have hf_nn : ∀ t : ℕ, 0 ≤ f t := fun t => by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ a t := by
      exact_mod_cast le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (ha1 t))
    dsimp [f]; exact div_nonneg (mul_nonneg (by positivity) (by linarith only [h2])) (by positivity)
  have hf_part : ∀ K : ℕ, ∑ t ∈ Finset.range K, f t = B K - B 0 := fun K => by
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, ih]; dsimp [f]; rw [hf_eq K]; ring
  have hf_sum : Summable f :=
    summable_of_sum_range_le (c := α - B 0) hf_nn fun K => by rw [hf_part K]; linarith only [hB_ub K]
  have hf_tsum : ∑' t : ℕ, f t = α - B 0 :=
    cbos_hf_tsum_eval f g α (B 0) (u 0 : ℝ) hf_sum
      (fun t => by dsimp [f, g]; rw [pow_succ]; ring) hB0 hα_ser
  intro N
  have hhas := hf_sum.hasSum
  rw [hf_tsum] at hhas
  have hsplit : α - B 0 = (α - B N) + ∑ t ∈ Finset.range N, f t := by rw [hf_part N]; ring
  rw [hsplit] at hhas
  have hswap : (fun k : ℕ => f (N + k)) = (fun k : ℕ => f (k + N)) := by
    ext k; exact congrArg f (Nat.add_comm N k)
  change HasSum (fun k : ℕ => f (N + k)) (α - B N)
  rw [hswap]
  simpa only [add_sub_cancel_right] using (hasSum_nat_add_iff' (f := f) N).mpr hhas

private lemma cbos_scale_tail_to_E
    (u a S : ℕ → ℕ) (α : ℝ) (B R E : ℕ → ℝ) (N : ℕ)
    (hS_mono : ∀ k : ℕ, S N ≤ S (N + k))
    (hB_def : B N = (2 : ℝ) ^ S N * ((u N : ℝ) + 1) / (3 : ℝ) ^ N)
    (hR_def : R N = α * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N) - (u N : ℝ))
    (hE_def : E N = R N - 1)
    (htail : HasSum (fun k : ℕ =>
      (2 : ℝ) ^ S (N + k) * ((2 : ℝ) ^ a (N + k) - 2) / (3 : ℝ) ^ (N + k + 1)) (α - B N)) :
    HasSum (fun k : ℕ =>
      (2 : ℝ) ^ (S (N + k) - S N) * ((2 : ℝ) ^ a (N + k) - 2) / (3 : ℝ) ^ (k + 1)) (E N) := by
  have hscaled := htail.mul_left ((3 : ℝ) ^ N / (2 : ℝ) ^ S N)
  have hterm_eq : (fun k : ℕ => ((3 : ℝ) ^ N / (2 : ℝ) ^ S N) *
      ((2 : ℝ) ^ S (N + k) * ((2 : ℝ) ^ a (N + k) - 2) / (3 : ℝ) ^ (N + k + 1))) =
      fun k : ℕ => (2 : ℝ) ^ (S (N + k) - S N) * ((2 : ℝ) ^ a (N + k) - 2) / (3 : ℝ) ^ (k + 1) := by
    ext k
    have h2split : (2 : ℝ) ^ S (N + k) = (2 : ℝ) ^ S N * (2 : ℝ) ^ (S (N + k) - S N) := by
      rw [← pow_add, Nat.add_sub_cancel' (hS_mono k)]
    have h3split : (3 : ℝ) ^ (N + k + 1) = (3 : ℝ) ^ N * (3 : ℝ) ^ (k + 1) := by
      rw [← pow_add, show N + (k + 1) = N + k + 1 by omega]
    rw [h2split, h3split]
    field_simp [(by positivity : (2 : ℝ) ^ S N ≠ 0), (by positivity : (3 : ℝ) ^ N ≠ 0)]
  have hval_eq : ((3 : ℝ) ^ N / (2 : ℝ) ^ S N) * (α - B N) = E N := by
    rw [hE_def, hR_def, hB_def]
    field_simp [(by positivity : (2 : ℝ) ^ S N ≠ 0), (by positivity : (3 : ℝ) ^ N ≠ 0)]
    ring
  rw [hterm_eq, hval_eq] at hscaled
  exact hscaled

private lemma cbos_exists_peak_ge
    (a S : ℕ → ℕ) (E : ℕ → ℝ) (ha1 : ∀ t : ℕ, 1 ≤ a t) (hE_pos : ∀ N : ℕ, 0 < E N)
    (hhas_E : ∀ N : ℕ, HasSum (fun k : ℕ =>
      (2 : ℝ) ^ (S (N + k) - S N) * ((2 : ℝ) ^ a (N + k) - 2) / (3 : ℝ) ^ (k + 1)) (E N)) :
    ∀ N₀ : ℕ, ∃ k : ℕ, N₀ ≤ k ∧ 2 ≤ a k := fun N₀ => by
  by_contra hno
  push Not at hno
  have hzero : ∀ k : ℕ, (2 : ℝ) ^ (S (N₀ + k) - S N₀) * ((2 : ℝ) ^ a (N₀ + k) - 2) / (3 : ℝ) ^ (k + 1) = 0 := by
    intro k
    have ha_k := ha1 (N₀ + k)
    have hlt2 := hno (N₀ + k) (by omega)
    have ha_eq : a (N₀ + k) = 1 := by omega
    rw [ha_eq]; norm_num
  have hE0 : E N₀ = 0 := by
    have hh := hhas_E N₀
    simp only [hzero] at hh
    exact hh.unique hasSum_zero
  linarith only [hE0, hE_pos N₀]

/-- **Exact Peak-Excess Series & Infinitely Many Peaks (`Track 45B`):**
Along any non-periodic Syracuse orbit `u` with convergent harmonic reciprocal series,
there exist infinitely many peaks (`2 ≤ syrExp u hu k`), and for every `N`, the remainder
excess `E(N) = R(N) - 1` equals the convergent infinite series
`∑' k, 2^(S(N+k) - S N) * (2^(a(N+k)) - 2) / 3^(k + 1)`. -/
theorem syr_exact_peak_excess_series
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) :
    let S : ℕ → ℕ := fun N => ∑ t ∈ Finset.range N, syrExp u hu t
    let R := syrArchimedeanRemainder u hu
    let E : ℕ → ℝ := fun N => R N - 1
    (∀ N₀ : ℕ, ∃ k : ℕ, N₀ ≤ k ∧ 2 ≤ syrExp u hu k) ∧
    (∀ N : ℕ, HasSum (fun k : ℕ =>
      (2 : ℝ) ^ (S (N + k) - S N) * ((2 : ℝ) ^ syrExp u hu (N + k) - 2) / (3 : ℝ) ^ (k + 1)) (E N)) := by
  intro S R E
  have hboot := harmonic_convergent_remainder_bootstrap_and_peak_series hu hC hser
  have htail : ∀ N : ℕ, HasSum (fun k : ℕ =>
      (2 : ℝ) ^ S (N + k) * ((2 : ℝ) ^ syrExp u hu (N + k) - 2) / (3 : ℝ) ^ (N + k + 1))
      (syrArchimedeanLimit u hu - (2 : ℝ) ^ S N * ((u N : ℝ) + 1) / (3 : ℝ) ^ N) :=
    cbos_hf_hasSum_tail u (syrExp u hu) S (syrArchimedeanLimit u hu)
      (fun N => (2 : ℝ) ^ S N * ((u N : ℝ) + 1) / (3 : ℝ) ^ N)
      (fun t => (syrExp_spec hu t).1) (by simp [S])
      (fun t => (hboot.2.2.2.1 t).symm) (fun K => (hboot.2.2.2.2.1 K).2) hboot.2.2.2.2.2.1
  have hhas_E : ∀ N : ℕ, HasSum (fun k : ℕ =>
      (2 : ℝ) ^ (S (N + k) - S N) * ((2 : ℝ) ^ syrExp u hu (N + k) - 2) / (3 : ℝ) ^ (k + 1)) (E N) :=
    fun N => cbos_scale_tail_to_E u (syrExp u hu) S (syrArchimedeanLimit u hu)
      (fun N => (2 : ℝ) ^ S N * ((u N : ℝ) + 1) / (3 : ℝ) ^ N) R E N
      (fun k => Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_right N k)))
      rfl rfl rfl (htail N)
  refine ⟨cbos_exists_peak_ge (syrExp u hu) S E (fun t => (syrExp_spec hu t).1)
    (fun N => by have hR := hboot.2.1 N; dsimp [E]; linarith only [hR]) hhas_E, hhas_E⟩

end CollatzAnalytic.CriticalBetaOneSeriesAndPeakExcessCore

-- APAF Bioinformatics | CriticalBetaOneSeriesAndPeakExcessCore.lean | Approved | 2026-12-13
