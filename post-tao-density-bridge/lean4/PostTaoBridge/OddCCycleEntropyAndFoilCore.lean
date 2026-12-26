/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoLogWuPadeKappa9
import PostTaoBridge.CycleWordEntropyAnnihilation
import PostTaoBridge.ConditionalCycleFiniteness
import PostTaoBridge.OddCValleySparsityAndCycleCollapseCore

/-!
# Odd-`c` Wu `κ = 9` Cycle Entropy, Primitive-Divisor Rényi Decay, & `3x - c` Foil (`PT #274`)

Universal odd-`c` (`c : ℕ`, `c % 2 = 1`, `c % 3 ≠ 0`) lift of the remaining un-lifted theorems in
`GeomCycleParameterExplosion`, `CycleWordEntropyAnnihilation`, and `ConditionalCycleFiniteness`,
sharpened from `κ = 14` to unconditional **Wu `κ = 9`** via
`CollatzAnalytic.TwoLogWuPadeKappa9.linear_form_two_log_kappa9_unconditional` and reusing
`odd_c_kappa_cycle_min_and_necklace_count`, `everett_coin_flip_stopping_tail_bound`,
`neg_log_collisionEnergy_le_finEntropy`, `f1_minus_foil_violates_stopping_tail_hypothesis`, and
`odd_c_five_trap_cycles_and_c3_sharpness_cert` with zero cloned helpers:

1. **`odd_c_kappa9_denom_lower_bound` & `odd_c_kappa9_cycle_min_cap`:**
   For `HasTwoLogMeasure 9 C₉` (`1 ≤ C₉`), every `1 ≤ S` and `3 ^ A < 2 ^ S` obeys
   `(2 : ℝ) ^ S / (2 * C₉ * (S : ℝ) ^ 9) ≤ ((2 ^ S - 3 ^ A : ℕ) : ℝ)`, and every minimal `S`-step
   odd-`c` cycle obeys `(n : ℝ) ≤ ((c : ℝ) * C₉ / 3) * (S : ℝ) ^ 10`.
2. **`sub_tenth_power_period_excludes_large_odd_c_cycles`:**
   Any asymptotic floor `a * S ^ β ≤ n` (`0 < a`, `10 < β`) excludes all sufficiently large odd-`c`
   cycle periods `S ≥ S₀` (sharpening `β > 15` to `β > 10` for every odd `c`).
3. **`bounded_period_and_polylog_period_odd_c_cycle_exclusion`:**
   Bounded-period minimal odd-`c` cycle minima (`S ≤ S₀`) have `HasDyadicShellDecay` and
   `HasNaturalDensityZero`; polylogarithmic-period minimal odd-`c` cycles (`S ≤ C * (k + 1) ^ m`,
   `2 ^ k ≤ n`) are empty across all shells `k ≥ k₀`.
4. **`polynomial_cycle_word_entropy_annihilation_odd_c`:**
   Every realised period-`S` minimal odd-`c` cycle-seed set lies in `[1, ⌊(c * C₉ / 3) * S ^ 10⌋]`
   and obeys `(realizedSeeds.card : ℝ) ≤ ((c : ℝ) * C₉ / 3 + 1) * (S : ℝ) ^ (41 / 4)` (sharpening
   `S ^ (61 / 4)` to `S ^ (41 / 4)`), paired with `everett_coin_flip_stopping_tail_bound`.
5. **`mod_divisor_renyi_collision_ghost_decay_odd_c`:**
   On the reduced primitive divisor `D' := (2 ^ S - 3 ^ m) / Nat.gcd c (2 ^ S - 3 ^ m)`, flattened
   Rényi collision energy `collisionEnergy p ≤ (1 + ε) / D'` forces
   `finEntropy p ≥ log D' - log (1 + ε)` and
   `(p 0) ^ 2 ≤ (1 + ε) * c * (2 * C₉ * S ^ 9) / 2 ^ S`.
6. **`f1_minus_c_foil_violates_stopping_tail_odd_c` & `cycle_entropy_five_trap_and_foil_witness`:**
   Defines `f1MinusShortcutC c n := if n % 2 = 0 then n / 2 else (3 * n - c) / 2`, proves exact
   scaling `f1MinusShortcutC c (c * x) = c * f1MinusShortcut x`, yielding genuine non-dropping
   `3x - c` cycles at `5 * c` (period `3`) and `17 * c` (period `11`) for every odd `c`, paired
   with `3x + 5` trap-cycle compatibility (`{1, 19, 23}`, `D' = 1`), `3x - 5` Foil `F1` cycles
   (`25, 85`), and even-`c` scaling sharpness (`c = 2`).

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCCycleEntropyAndFoilCore

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open CollatzAnalytic.TwoLogWuPadeKappa9
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.CycleWordEntropyAnnihilation
open PostTaoBridge.ConditionalCycleFiniteness
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCBohmValleyDriftBase
open PostTaoBridge.OddCValleySparsityAndCycleCollapseCore

/-! ## 1. Wu `κ = 9` Denominator Bound & Odd-`c` Minimum-Element Cap -/

private lemma three_pow_lt_two_pow_le {A S : ℕ} (hlt : 3 ^ A < 2 ^ S) : A ≤ S := by
  by_contra hnot
  have h2le3 : 2 ^ A ≤ 3 ^ A := Nat.pow_le_pow_left (by decide) A
  have hSltA : 2 ^ S < 2 ^ A := Nat.pow_lt_pow_right (by decide) (Nat.lt_of_not_le hnot)
  omega

/-- Unconditional-style `κ = 9` cycle-denominator lower bound from `HasTwoLogMeasure 9 C₉`
(`1 ≤ C₉`). -/
theorem odd_c_kappa9_denom_lower_bound (C₉ : ℝ) (h9 : HasTwoLogMeasure 9 C₉) (hC1 : 1 ≤ C₉)
    (S A : ℕ) (hS : 1 ≤ S) (hlt : 3 ^ A < 2 ^ S) :
    (2 : ℝ) ^ S / (2 * C₉ * (S : ℝ) ^ 9) ≤ ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by
  have hsub : ((2 ^ S - 3 ^ A : ℕ) : ℝ) = (2 : ℝ) ^ S - (3 : ℝ) ^ A := by
    rw [Nat.cast_sub hlt.le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  rw [hsub]
  have hS_real : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hS9 : (1 : ℝ) ≤ (S : ℝ) ^ 9 := one_le_pow₀ hS_real
  have hden_ge : (2 : ℝ) ≤ 2 * C₉ * (S : ℝ) ^ 9 := by nlinarith
  by_cases hhalf : 2 * 3 ^ A ≤ 2 ^ S
  · have hhalfR : 2 * (3 : ℝ) ^ A ≤ (2 : ℝ) ^ S := by exact_mod_cast hhalf
    have hdiff : (2 : ℝ) ^ S / 2 ≤ (2 : ℝ) ^ S - (3 : ℝ) ^ A := by linarith
    exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge).trans hdiff
  · push Not at hhalf
    have hhalfR : (2 : ℝ) ^ S < 2 * (3 : ℝ) ^ A := by exact_mod_cast hhalf
    have hAS : A ≤ S := three_pow_lt_two_pow_le hlt
    have hlin := h9.2.2 S A hS hAS
    have hpos : 0 < (S : ℝ) * log 2 - (A : ℝ) * log 3 := linear_form_pos A S hlt
    rw [abs_of_pos hpos, show (S : ℝ) ^ (9 : ℝ) = (S : ℝ) ^ (9 : ℕ) by norm_cast] at hlin
    have hform : (1 : ℝ) / (C₉ * (S : ℝ) ^ 9) ≤ (S : ℝ) * log 2 - (A : ℝ) * log 3 := by
      rw [div_le_iff₀ (by positivity)]
      exact hlin
    have hmul : (2 : ℝ) ^ S / (2 * C₉ * (S : ℝ) ^ 9) ≤
        (3 : ℝ) ^ A * ((S : ℝ) * log 2 - (A : ℝ) * log 3) := by
      calc (2 : ℝ) ^ S / (2 * C₉ * (S : ℝ) ^ 9)
          = ((2 : ℝ) ^ S / 2) * (1 / (C₉ * (S : ℝ) ^ 9)) := by ring
        _ ≤ (3 : ℝ) ^ A * (1 / (C₉ * (S : ℝ) ^ 9)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (3 : ℝ) ^ A * ((S : ℝ) * log 2 - (A : ℝ) * log 3) :=
            mul_le_mul_of_nonneg_left hform (by positivity)
    exact hmul.trans (pow_sub_ge_linear_form A S)

/-- Odd-`c` Wu `κ = 9` minimum-element polynomial cap `(n : ℝ) ≤ (c * C₉ / 3) * S ^ 10`. -/
theorem odd_c_kappa9_cycle_min_cap {c : ℕ} (hc_odd : c % 2 = 1)
    (C₉ : ℝ) (h9 : HasTwoLogMeasure 9 C₉) (n A S : ℕ)
    (hcyc : HasOddCCycleWith c n A S)
    (hmin : ∀ t < S, n ≤ Nat.iterate (collatzShortcutC c) t n) :
    (n : ℝ) ≤ ((c : ℝ) * C₉ / 3) * (S : ℝ) ^ 10 := by
  have hres := odd_c_kappa_cycle_min_and_necklace_count hc_odd 9 C₉ h9 S hcyc.2.1 {n}
    (fun x hx => by simp only [Finset.mem_singleton] at hx; exact hx ▸ ⟨A, hcyc, hmin⟩)
    (n : ℝ) 0 (by exact_mod_cast hcyc.1)
    (by simpa using (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hcyc.1))
  have h := (hres.1 n (Finset.mem_singleton_self n)).2
  rwa [show (9 : ℝ) + 1 = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h

/-! ## 2. `β > 10` Period Exclusion, Bounded/Polylog Shell Exclusion, & `O_c(S^(41/4))` Seeds -/

/-- Any asymptotic minimum floor `a * S ^ β ≤ n` (`0 < a`, `10 < β`) excludes all sufficiently
large odd-`c` cycle periods `S ≥ S₀` (sharpening `β > 15` to `β > 10`). -/
theorem sub_tenth_power_period_excludes_large_odd_c_cycles {c : ℕ} (hc_odd : c % 2 = 1)
    (C₉ : ℝ) (h9 : HasTwoLogMeasure 9 C₉)
    (a β : ℝ) (ha : 0 < a) (hβ : 10 < β) (S₁ : ℕ)
    (hfloor : ∀ n A S : ℕ, S₁ ≤ S → HasOddCCycleWith c n A S →
      (∀ t < S, n ≤ Nat.iterate (collatzShortcutC c) t n) → a * (S : ℝ) ^ β ≤ (n : ℝ)) :
    ∃ S₀ : ℕ, ∀ n A S : ℕ, S₀ ≤ S →
      (∀ t < S, n ≤ Nat.iterate (collatzShortcutC c) t n) → ¬ HasOddCCycleWith c n A S := by
  have htend : Filter.Tendsto (fun S : ℕ => (S : ℝ) ^ (β - 10)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  rw [Filter.tendsto_atTop_atTop] at htend
  obtain ⟨S₂, hS₂⟩ := htend (((c : ℝ) * C₉ / 3) / a + 1)
  refine ⟨max (max S₁ S₂) 1, fun n A S hS hmin hcyc => ?_⟩
  have hS1 : S₁ ≤ S := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hS
  have hS2 : S₂ ≤ S := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hS
  have hS_pos : 1 ≤ S := le_trans (le_max_right _ _) hS
  have hS_Rpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_pos
  have hlow := hfloor n A S hS1 hcyc hmin
  have hup := odd_c_kappa9_cycle_min_cap hc_odd C₉ h9 n A S hcyc hmin
  have hlt_ratio : ((c : ℝ) * C₉ / 3) / a < (S : ℝ) ^ (β - 10) := by linarith [hS₂ S hS2]
  have hmul : (c : ℝ) * C₉ / 3 < a * (S : ℝ) ^ (β - 10) :=
    ((div_lt_iff₀ ha).mp hlt_ratio).trans_eq (by ring)
  have hmul_10 : ((c : ℝ) * C₉ / 3) * (S : ℝ) ^ (10 : ℝ) <
      (a * (S : ℝ) ^ (β - 10)) * (S : ℝ) ^ (10 : ℝ) :=
    mul_lt_mul_of_pos_right hmul (Real.rpow_pos_of_pos hS_Rpos _)
  have hcomb : (a * (S : ℝ) ^ (β - 10)) * (S : ℝ) ^ (10 : ℝ) = a * (S : ℝ) ^ β := by
    rw [mul_assoc, ← Real.rpow_add hS_Rpos]; ring_nf
  have hup_rpow : (n : ℝ) ≤ ((c : ℝ) * C₉ / 3) * (S : ℝ) ^ (10 : ℝ) := by
    rwa [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact lt_irrefl (n : ℝ) (lt_of_le_of_lt hup_rpow (lt_of_lt_of_le (hmul_10.trans_eq hcomb) hlow))

/-- Bounded-period minimal odd-`c` cycle minima have natural density `0`, and polylogarithmic-period
minimal odd-`c` cycles (`S ≤ C * (k + 1) ^ m`, `2 ^ k ≤ n`) are empty for all `k ≥ k₀`. -/
theorem bounded_period_and_polylog_period_odd_c_cycle_exclusion {c : ℕ} (hc_odd : c % 2 = 1)
    (C₉ : ℝ) (h9 : HasTwoLogMeasure 9 C₉) :
    (∀ S₀ : ℕ,
      let E_S := {n : ℕ | ∃ A S, S ≤ S₀ ∧ HasOddCCycleWith c n A S ∧
        ∀ t < S, n ≤ Nat.iterate (collatzShortcutC c) t n}
      HasDyadicShellDecay E_S ∧ HasNaturalDensityZero E_S) ∧
    (∀ (C : ℝ) (_hC : 0 ≤ C) (m : ℕ),
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ n A S : ℕ, 2 ^ k ≤ n →
        (S : ℝ) ≤ C * ((k + 1 : ℕ) : ℝ) ^ m →
        (∀ t < S, n ≤ Nat.iterate (collatzShortcutC c) t n) →
        ¬ HasOddCCycleWith c n A S) := by
  have hC9_pos : 0 < C₉ := h9.2.1
  refine ⟨fun S₀ => ?_, fun C hC m => ?_⟩
  · intro E_S
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (((c : ℝ) * C₉ / 3) * (S₀ : ℝ) ^ 10)
    have h2pow : ∀ k : ℕ, k ≤ 2 ^ k := fun k => by
      induction k with
      | zero => decide
      | succ k ih => have := Nat.one_le_pow k 2 (by decide); rw [pow_succ, Nat.mul_two]; omega
    have hempty : ∀ k ≥ k₀, dyadicShell E_S k = ∅ := by
      intro k hk
      rw [Finset.eq_empty_iff_forall_notMem]
      intro n hn
      rw [dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
      rcases hn.2 with ⟨A, S, hSS₀, hcyc, hmin⟩
      have hcap := odd_c_kappa9_cycle_min_cap hc_odd C₉ h9 n A S hcyc hmin
      have h2k_le : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hn.1.1
      have hS10 : (S : ℝ) ^ 10 ≤ (S₀ : ℝ) ^ 10 :=
        pow_le_pow_left₀ (Nat.cast_nonneg S) (by exact_mod_cast hSS₀) 10
      have hle_tot : (2 : ℝ) ^ k ≤ ((c : ℝ) * C₉ / 3) * (S₀ : ℝ) ^ 10 :=
        h2k_le.trans (hcap.trans (mul_le_mul_of_nonneg_left hS10 (by positivity)))
      have hk_le_2k : (k₀ : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast le_trans hk (h2pow k)
      linarith
    have hdecay : HasDyadicShellDecay E_S := by
      rw [HasDyadicShellDecay, Metric.tendsto_atTop]
      intro ε hε
      refine ⟨k₀, fun k hk => ?_⟩
      unfold dyadicShellDensity
      rw [hempty k hk, Finset.card_empty, Nat.cast_zero, zero_div, Real.dist_eq, sub_zero, abs_zero]
      exact hε
    exact ⟨hdecay, dyadic_shell_decay_implies_natural_density_zero E_S hdecay⟩
  · let D : ℝ := ((c : ℝ) * C₉ / 3) * C ^ 10
    let E := 10 * m
    have htend : Filter.Tendsto (fun k : ℕ => D * ((k + 1 : ℕ) : ℝ) ^ E / (2 : ℝ) ^ k)
        Filter.atTop (nhds 0) := by
      have hlin : Filter.Tendsto (fun k : ℕ => ((k : ℝ) ^ E) * (1 / 2 : ℝ) ^ k)
          Filter.atTop (nhds 0) :=
        tendsto_pow_const_mul_const_pow_of_abs_lt_one E (by norm_num : |(1 / 2 : ℝ)| < 1)
      have hconst := (hlin.comp (Filter.tendsto_add_atTop_nat 1)).const_mul (2 * D)
      have hsimp : (fun k : ℕ => (2 * D) * ((((k + 1 : ℕ) : ℝ) ^ E) * (1 / 2 : ℝ) ^ (k + 1))) =
          (fun k : ℕ => D * ((k + 1 : ℕ) : ℝ) ^ E / (2 : ℝ) ^ k) := by
        funext k; rw [pow_succ, one_div, inv_pow, ← div_eq_mul_inv]; ring
      rw [mul_zero] at hconst
      exact hsimp ▸ hconst
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨k₀, hk₀⟩ := htend 1 (by norm_num)
    refine ⟨k₀, fun k hk n A S h2k hSbd hmin hcyc => ?_⟩
    have hcap := odd_c_kappa9_cycle_min_cap hc_odd C₉ h9 n A S hcyc hmin
    have h2kR : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast h2k
    have hSpow : (S : ℝ) ^ 10 ≤ (C * ((k + 1 : ℕ) : ℝ) ^ m) ^ 10 :=
      pow_le_pow_left₀ (Nat.cast_nonneg S) hSbd 10
    have hrhs : ((c : ℝ) * C₉ / 3) * (C * ((k + 1 : ℕ) : ℝ) ^ m) ^ 10 =
        D * ((k + 1 : ℕ) : ℝ) ^ E := by
      dsimp [D, E]; rw [mul_pow, ← pow_mul, mul_comm m 10]; ring
    have h2k_le : (2 : ℝ) ^ k ≤ D * ((k + 1 : ℕ) : ℝ) ^ E :=
      h2kR.trans (hcap.trans ((mul_le_mul_of_nonneg_left hSpow (by positivity)).trans_eq hrhs))
    have hratio_ge : 1 ≤ D * ((k + 1 : ℕ) : ℝ) ^ E / (2 : ℝ) ^ k :=
      (one_le_div (by positivity)).mpr h2k_le
    have hD_nn : 0 ≤ D := mul_nonneg (by positivity) (pow_nonneg hC 10)
    have hdist := hk₀ k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (mul_nonneg hD_nn (by positivity)) (by positivity))]
      at hdist
    linarith

/-- Odd-`c` Wu `κ = 9` polynomial cycle-seed compression (`O_c(S ^ (41 / 4))`), sharpening
`S ^ (61 / 4)` to `S ^ (41 / 4)` and paired with `everett_coin_flip_stopping_tail_bound`. -/
theorem polynomial_cycle_word_entropy_annihilation_odd_c {c : ℕ} (hc_odd : c % 2 = 1)
    (C₉ : ℝ) (h9 : HasTwoLogMeasure 9 C₉) (S : ℕ) (hS : 1 ≤ S) :
    let B := Nat.floor (((c : ℝ) * C₉ / 3) * (S : ℝ) ^ 10)
    let realizedSeeds := (Finset.Icc 1 B).filter fun n =>
      ∃ A, HasOddCCycleWith c n A S ∧ ∀ t < S, n ≤ Nat.iterate (collatzShortcutC c) t n
    (∀ n A : ℕ, HasOddCCycleWith c n A S →
      (∀ t < S, n ≤ Nat.iterate (collatzShortcutC c) t n) → n ∈ realizedSeeds) ∧
    (realizedSeeds.card : ℝ) ≤ ((c : ℝ) * C₉ / 3 + 1) * (S : ℝ) ^ ((41 : ℝ) / 4) ∧
    (((Finset.univ : Finset (Fin S → Bool)).filter fun w =>
      (S : ℝ) * Real.log 2 ≤ ((Finset.univ.filter (fun i => w i = true)).card : ℝ) * Real.log 3).card : ℝ) ≤
      (2 : ℝ) ^ ((95 / 100 : ℝ) * (S : ℝ)) := by
  intro B realizedSeeds
  have hC9_pos : 0 < C₉ := h9.2.1
  have hmem : ∀ n A : ℕ, HasOddCCycleWith c n A S →
      (∀ t < S, n ≤ Nat.iterate (collatzShortcutC c) t n) → n ∈ realizedSeeds := by
    intro n A hcyc hmin
    have hcap := odd_c_kappa9_cycle_min_cap hc_odd C₉ h9 n A S hcyc hmin
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hcyc.1, Nat.le_floor hcap⟩, A, hcyc, hmin⟩
  have hcard : (realizedSeeds.card : ℝ) ≤ ((c : ℝ) * C₉ / 3 + 1) * (S : ℝ) ^ ((41 : ℝ) / 4) := by
    have hnat : realizedSeeds.card ≤ B := by
      calc realizedSeeds.card ≤ (Finset.Icc 1 B).card := Finset.card_filter_le _ _
        _ = B := by rw [Nat.card_Icc]; omega
    have hB_le : (B : ℝ) ≤ ((c : ℝ) * C₉ / 3) * (S : ℝ) ^ 10 := Nat.floor_le (by positivity)
    have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hpow : (S : ℝ) ^ (10 : ℝ) ≤ (S : ℝ) ^ ((41 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
    have hR : (realizedSeeds.card : ℝ) ≤ ((c : ℝ) * C₉ / 3) * (S : ℝ) ^ (10 : ℝ) := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact (Nat.cast_le.mpr hnat).trans hB_le
    exact hR.trans (mul_le_mul (by linarith) hpow (by positivity) (by positivity))
  exact ⟨hmem, hcard, everett_coin_flip_stopping_tail_bound S⟩

/-! ## 3. Primitive-Divisor Rényi Collision Ghost Decay (Odd `c`, Wu `κ = 9`) -/

/-- Flattened Rényi collision energy on the reduced primitive cycle divisor
`D' := (2 ^ S - 3 ^ m) / Nat.gcd c (2 ^ S - 3 ^ m)` forces near-maximal Shannon entropy and
exponential `2 ^ (-S)` ghost suppression scaled by `c * (2 * C₉ * S ^ 9)`. -/
theorem mod_divisor_renyi_collision_ghost_decay_odd_c
    (C₉ : ℝ) (h9 : HasTwoLogMeasure 9 C₉) (hC1 : 1 ≤ C₉)
    (c S m : ℕ) (hc : 1 ≤ c) (hS : 1 ≤ S) (hlt : 3 ^ m < 2 ^ S)
    [NeZero ((2 ^ S - 3 ^ m) / Nat.gcd c (2 ^ S - 3 ^ m))]
    (p : ZMod ((2 ^ S - 3 ^ m) / Nat.gcd c (2 ^ S - 3 ^ m)) → ℝ)
    (hnonneg : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    {ε : ℝ} (_hε : 0 ≤ ε)
    (hE : collisionEnergy p ≤
      (1 + ε) / (((2 ^ S - 3 ^ m) / Nat.gcd c (2 ^ S - 3 ^ m) : ℕ) : ℝ)) :
    let D' := (2 ^ S - 3 ^ m) / Nat.gcd c (2 ^ S - 3 ^ m)
    Real.log (D' : ℝ) - Real.log (1 + ε) ≤ finEntropy p ∧
      (p 0) ^ 2 ≤ (1 + ε) * (c : ℝ) * (2 * C₉ * (S : ℝ) ^ 9) / (2 : ℝ) ^ S := by
  intro D'
  let D := 2 ^ S - 3 ^ m
  let g := Nat.gcd c D
  have hD_pos : 1 ≤ D := Nat.sub_pos_of_lt hlt
  have hg_dvd_D : g ∣ D := Nat.gcd_dvd_right c D
  have hg_le_c : g ≤ c := Nat.le_of_dvd hc (Nat.gcd_dvd_left c D)
  have hD_eq : g * D' = D := Nat.mul_div_cancel' hg_dvd_D
  have hD'_pos : 1 ≤ D' := Nat.pos_of_ne_zero fun hz => by
    rw [hz, mul_zero] at hD_eq; omega
  have hD'_Rpos : (0 : ℝ) < (D' : ℝ) := Nat.cast_pos.mpr hD'_pos
  have hD_Rpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hrenyi := neg_log_collisionEnergy_le_finEntropy p hnonneg hsum
  have hE_pos : 0 < collisionEnergy p := by
    by_contra hle
    have hE0 : collisionEnergy p = 0 :=
      le_antisymm (le_of_not_gt hle) (Finset.sum_nonneg fun x _ => sq_nonneg (p x))
    have hall0 : ∀ x, p x = 0 := fun x => sq_eq_zero_iff.mp (le_antisymm
      (hE0 ▸ Finset.single_le_sum (fun y _ => sq_nonneg (p y)) (Finset.mem_univ x))
      (sq_nonneg _))
    linarith [show ∑ x : ZMod D', p x = 0 from Finset.sum_eq_zero fun x _ => hall0 x]
  have hlog_E : Real.log (collisionEnergy p) ≤ Real.log (1 + ε) - Real.log (D' : ℝ) := by
    have h1 := Real.log_le_log hE_pos hE
    rw [Real.log_div (by linarith) hD'_Rpos.ne'] at h1
    exact h1
  have hH_ge : Real.log (D' : ℝ) - Real.log (1 + ε) ≤ finEntropy p := by linarith
  have hp0_sq : (p 0) ^ 2 ≤ collisionEnergy p :=
    Finset.single_le_sum (fun y _ => sq_nonneg (p y)) (Finset.mem_univ (0 : ZMod D'))
  have hD_le_cD' : (D : ℝ) ≤ (c : ℝ) * (D' : ℝ) := by
    have hnat : D ≤ c * D' := by rw [← hD_eq]; exact Nat.mul_le_mul_right D' hg_le_c
    exact_mod_cast hnat
  have hinv_D' : 1 / (D' : ℝ) ≤ (c : ℝ) / (D : ℝ) := by
    rw [div_le_div_iff₀ hD'_Rpos hD_Rpos]; linarith
  have hden := odd_c_kappa9_denom_lower_bound C₉ h9 hC1 S m hS hlt
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ S / (2 * C₉ * (S : ℝ) ^ 9) := by
    have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
    positivity
  have hinv_D : 1 / (D : ℝ) ≤ (2 * C₉ * (S : ℝ) ^ 9) / (2 : ℝ) ^ S := by
    have h := one_div_le_one_div_of_le hden_pos hden
    rwa [one_div_div] at h
  have hp0_bd : (p 0) ^ 2 ≤ (1 + ε) * (c : ℝ) * (2 * C₉ * (S : ℝ) ^ 9) / (2 : ℝ) ^ S := by
    calc (p 0) ^ 2 ≤ collisionEnergy p := hp0_sq
      _ ≤ (1 + ε) / (D' : ℝ) := hE
      _ = (1 + ε) * (1 / (D' : ℝ)) := by ring
      _ ≤ (1 + ε) * ((c : ℝ) / (D : ℝ)) := mul_le_mul_of_nonneg_left hinv_D' (by linarith)
      _ = (1 + ε) * (c : ℝ) * (1 / (D : ℝ)) := by ring
      _ ≤ (1 + ε) * (c : ℝ) * ((2 * C₉ * (S : ℝ) ^ 9) / (2 : ℝ) ^ S) :=
          mul_le_mul_of_nonneg_left hinv_D (by positivity)
      _ = (1 + ε) * (c : ℝ) * (2 * C₉ * (S : ℝ) ^ 9) / (2 : ℝ) ^ S := by ring
  exact ⟨hH_ge, hp0_bd⟩

/-! ## 4. Universal `3x - c` Foil `F1`, `3x + 5` Compatibility, & Principal `#274` -/

/-- Generalised `3x - c` shortcut map (Foil `F1` family). -/
def f1MinusShortcutC (c n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n - c) / 2

/-- Exact `c`-scaling `f1MinusShortcutC c (c * x) = c * f1MinusShortcut x` for every odd `c`. -/
theorem f1MinusShortcutC_mul {c : ℕ} (hc_odd : c % 2 = 1) (x : ℕ) :
    f1MinusShortcutC c (c * x) = c * f1MinusShortcut x := by
  unfold f1MinusShortcutC f1MinusShortcut
  have hpar : (c * x) % 2 = x % 2 := by rw [Nat.mul_mod, hc_odd, one_mul, Nat.mod_mod]
  by_cases hev : x % 2 = 0
  · simp only [hpar, hev, ↓reduceIte]
    have h2 : 2 ∣ x := Nat.dvd_of_mod_eq_zero hev
    rw [Nat.mul_div_assoc c h2]
  · simp only [hpar, hev, ↓reduceIte]
    have hsub : 3 * (c * x) - c = c * (3 * x - 1) := by
      have : 3 * (c * x) = c * (3 * x) := by ring
      rw [this, Nat.mul_sub_left_distrib, mul_one]
    rw [hsub]
    have h2 : 2 ∣ 3 * x - 1 := by omega
    rw [Nat.mul_div_assoc c h2]

private lemma f1MinusShortcutC_iterate_mul {c : ℕ} (hc_odd : c % 2 = 1) (t x : ℕ) :
    Nat.iterate (f1MinusShortcutC c) t (c * x) = c * Nat.iterate f1MinusShortcut t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, f1MinusShortcutC_mul hc_odd, ih]

/-- For every odd `c ≥ 1`, the `3x - c` foil sustains genuine non-dropping cycles at `5 * c`
(period `3`) and `17 * c` (period `11`), certifying universal `+c ↔ -c` sign sensitivity. -/
theorem f1_minus_c_foil_violates_stopping_tail_odd_c {c : ℕ} (hc_odd : c % 2 = 1) :
    (Nat.iterate (f1MinusShortcutC c) 3 (5 * c) = 5 * c ∧
      ∀ t : ℕ, 5 * c ≤ Nat.iterate (f1MinusShortcutC c) t (5 * c)) ∧
    (Nat.iterate (f1MinusShortcutC c) 11 (17 * c) = 17 * c ∧
      ∀ t : ℕ, 17 * c ≤ Nat.iterate (f1MinusShortcutC c) t (17 * c)) := by
  have hf1 := f1_minus_foil_violates_stopping_tail_hypothesis
  refine ⟨⟨?_, fun t => ?_⟩, ⟨?_, fun t => ?_⟩⟩
  · rw [mul_comm 5 c, f1MinusShortcutC_iterate_mul hc_odd 3 5, hf1.1.1]
  · rw [mul_comm 5 c, f1MinusShortcutC_iterate_mul hc_odd t 5]
    exact Nat.mul_le_mul_left c (hf1.1.2 t)
  · rw [mul_comm 17 c, f1MinusShortcutC_iterate_mul hc_odd 11 17, hf1.2.1]
  · rw [mul_comm 17 c, f1MinusShortcutC_iterate_mul hc_odd t 17]
    exact Nat.mul_le_mul_left c (hf1.2.2 t)

/-- Certified `3x + 5` trap-cycle compatibility (`{1, 19, 23}`, `D' = 1`), `3x - 5` Foil `F1`
non-dropping cycles (`25, 85`), and even-`c` scaling sharpness (`c = 2`). -/
theorem cycle_entropy_five_trap_and_foil_witness :
    (HasOddCCycleWith 5 1 1 3 ∧ (2 ^ 3 - 3 ^ 1) / Nat.gcd 5 (2 ^ 3 - 3 ^ 1) = 1 ∧
      HasOddCCycleWith 5 19 3 5 ∧ (2 ^ 5 - 3 ^ 3) / Nat.gcd 5 (2 ^ 5 - 3 ^ 3) = 1 ∧
      HasOddCCycleWith 5 23 3 5) ∧
    (Nat.iterate (f1MinusShortcutC 5) 3 25 = 25 ∧
      Nat.iterate (f1MinusShortcutC 5) 11 85 = 85 ∧
      f1MinusShortcutC 5 25 = 35 ∧ f1MinusShortcutC 5 35 = 50 ∧ f1MinusShortcutC 5 50 = 25) ∧
    (f1MinusShortcutC 2 (2 * 5) ≠ 2 * f1MinusShortcut 5) := by
  have hcert := odd_c_five_trap_cycles_and_c3_sharpness_cert
  have h5f := f1_minus_c_foil_violates_stopping_tail_odd_c (c := 5) (by decide)
  exact ⟨⟨hcert.1.1, by decide, hcert.2.1.1, by decide, hcert.2.2.1.1⟩,
    ⟨by simpa using h5f.1.1, by simpa using h5f.2.1, by decide, by decide, by decide⟩,
    by decide⟩

/-- **PT `#274` (`odd_c_cycle_entropy_and_foil_core`):**
Unconditional universal odd-`c` (`c % 2 = 1`, `c % 3 ≠ 0`) bundle combining Wu `κ = 9` denominator
and cycle-minimum caps (`(c * C₉ / 3) * S ^ 10`), `β > 10` period exclusion, bounded/polylog
cycle-shell exclusion, `O_c(S ^ (41 / 4))` cycle-seed compression, reduced primitive-divisor `D'`
Rényi collision ghost decay, universal `3x - c` Foil `F1` cycles (`5 * c, 17 * c`), `3x + 5` trap
compatibility (`{1, 19, 23}`), even-`c` sharpness, and `collatz_conjecture_closed = false`. -/
theorem odd_c_cycle_entropy_and_foil_core :
    (∃ C₉ : ℝ, HasTwoLogMeasure 9 C₉ ∧ 1 ≤ C₉ ∧
      (∀ (c S A : ℕ), 1 ≤ c → 1 ≤ S → 3 ^ A < 2 ^ S →
        (2 : ℝ) ^ S / (2 * C₉ * (S : ℝ) ^ 9) ≤ ((2 ^ S - 3 ^ A : ℕ) : ℝ)) ∧
      (∀ (c : ℕ), c % 2 = 1 → c % 3 ≠ 0 →
        (∀ n A S : ℕ, HasOddCCycleWith c n A S →
          (∀ t < S, n ≤ Nat.iterate (collatzShortcutC c) t n) →
          (n : ℝ) ≤ ((c : ℝ) * C₉ / 3) * (S : ℝ) ^ 10) ∧
        (∀ (a β : ℝ) (S₁ : ℕ), 0 < a → 10 < β →
          (∀ n A S : ℕ, S₁ ≤ S → HasOddCCycleWith c n A S →
            (∀ t < S, n ≤ Nat.iterate (collatzShortcutC c) t n) → a * (S : ℝ) ^ β ≤ (n : ℝ)) →
          ∃ S₀ : ℕ, ∀ n A S : ℕ, S₀ ≤ S →
            (∀ t < S, n ≤ Nat.iterate (collatzShortcutC c) t n) → ¬ HasOddCCycleWith c n A S) ∧
        (∀ S₀ : ℕ,
          let E_S := {n : ℕ | ∃ A S, S ≤ S₀ ∧ HasOddCCycleWith c n A S ∧
            ∀ t < S, n ≤ Nat.iterate (collatzShortcutC c) t n}
          HasDyadicShellDecay E_S ∧ HasNaturalDensityZero E_S) ∧
        (∀ (C : ℝ), 0 ≤ C → ∀ m : ℕ,
          ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ n A S : ℕ, 2 ^ k ≤ n →
            (S : ℝ) ≤ C * ((k + 1 : ℕ) : ℝ) ^ m →
            (∀ t < S, n ≤ Nat.iterate (collatzShortcutC c) t n) →
            ¬ HasOddCCycleWith c n A S) ∧
        (∀ (S : ℕ), 1 ≤ S →
          let B := Nat.floor (((c : ℝ) * C₉ / 3) * (S : ℝ) ^ 10)
          let realizedSeeds := (Finset.Icc 1 B).filter fun n =>
            ∃ A, HasOddCCycleWith c n A S ∧ ∀ t < S, n ≤ Nat.iterate (collatzShortcutC c) t n
          (realizedSeeds.card : ℝ) ≤ ((c : ℝ) * C₉ / 3 + 1) * (S : ℝ) ^ ((41 : ℝ) / 4)) ∧
        (∀ (S m : ℕ) (_hS : 1 ≤ S) (_hlt : 3 ^ m < 2 ^ S)
            [NeZero ((2 ^ S - 3 ^ m) / Nat.gcd c (2 ^ S - 3 ^ m))]
            (p : ZMod ((2 ^ S - 3 ^ m) / Nat.gcd c (2 ^ S - 3 ^ m)) → ℝ)
            (_hnn : ∀ x, 0 ≤ p x) (_hsum : ∑ x, p x = 1) {ε : ℝ} (_hε : 0 ≤ ε),
          collisionEnergy p ≤
            (1 + ε) / (((2 ^ S - 3 ^ m) / Nat.gcd c (2 ^ S - 3 ^ m) : ℕ) : ℝ) →
          Real.log (((2 ^ S - 3 ^ m) / Nat.gcd c (2 ^ S - 3 ^ m) : ℕ) : ℝ) - Real.log (1 + ε) ≤
              finEntropy p ∧
            (p 0) ^ 2 ≤ (1 + ε) * (c : ℝ) * (2 * C₉ * (S : ℝ) ^ 9) / (2 : ℝ) ^ S))) ∧
    (∀ c : ℕ, c % 2 = 1 →
      (Nat.iterate (f1MinusShortcutC c) 3 (5 * c) = 5 * c ∧
        ∀ t : ℕ, 5 * c ≤ Nat.iterate (f1MinusShortcutC c) t (5 * c)) ∧
      (Nat.iterate (f1MinusShortcutC c) 11 (17 * c) = 17 * c ∧
        ∀ t : ℕ, 17 * c ≤ Nat.iterate (f1MinusShortcutC c) t (17 * c))) ∧
    (HasOddCCycleWith 5 1 1 3 ∧ HasOddCCycleWith 5 19 3 5 ∧ HasOddCCycleWith 5 23 3 5 ∧
      Nat.iterate (f1MinusShortcutC 5) 3 25 = 25 ∧
      Nat.iterate (f1MinusShortcutC 5) 11 85 = 85 ∧
      f1MinusShortcutC 2 (2 * 5) ≠ 2 * f1MinusShortcut 5) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  obtain ⟨C₀, hC₀⟩ := linear_form_two_log_kappa9_unconditional
  let C₉ : ℝ := max 1 C₀
  have hC1 : 1 ≤ C₉ := le_max_left 1 C₀
  have h9 : HasTwoLogMeasure 9 C₉ :=
    ⟨hC₀.1, lt_of_lt_of_le zero_lt_one hC1, fun S A hS hAS =>
      (hC₀.2.2 S A hS hAS).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_right 1 C₀) (by positivity)) (abs_nonneg _))⟩
  refine ⟨⟨C₉, h9, hC1, fun _ S A _ hS hlt => odd_c_kappa9_denom_lower_bound C₉ h9 hC1 S A hS hlt,
    fun c hc_odd _ =>
      ⟨fun n A S hcyc hmin => odd_c_kappa9_cycle_min_cap hc_odd C₉ h9 n A S hcyc hmin,
       fun a β S₁ ha hβ hfl => sub_tenth_power_period_excludes_large_odd_c_cycles hc_odd C₉ h9 a β ha hβ S₁ hfl,
       (bounded_period_and_polylog_period_odd_c_cycle_exclusion hc_odd C₉ h9).1,
       (bounded_period_and_polylog_period_odd_c_cycle_exclusion hc_odd C₉ h9).2,
       fun S hS => (polynomial_cycle_word_entropy_annihilation_odd_c hc_odd C₉ h9 S hS).2.1,
       fun S m hS hlt _ p hnn hsum ε hε hE =>
         mod_divisor_renyi_collision_ghost_decay_odd_c C₉ h9 hC1 c S m (by omega) hS hlt p hnn hsum hε hE⟩⟩,
    fun _ hc => f1_minus_c_foil_violates_stopping_tail_odd_c hc,
    ⟨cycle_entropy_five_trap_and_foil_witness.1.1,
     cycle_entropy_five_trap_and_foil_witness.1.2.2.1,
     cycle_entropy_five_trap_and_foil_witness.1.2.2.2.2,
     cycle_entropy_five_trap_and_foil_witness.2.1.1,
     cycle_entropy_five_trap_and_foil_witness.2.1.2.1,
     cycle_entropy_five_trap_and_foil_witness.2.2⟩,
    ⟨false, rfl⟩⟩

end PostTaoBridge.OddCCycleEntropyAndFoilCore

/- APAF Bioinformatics | OddCCycleEntropyAndFoilCore.lean | Approved | 2026-12-26 -/
