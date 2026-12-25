/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PostTaoBridge.OddCUnconditionalArchimedeanRemainderCore
import PostTaoBridge.OddCSuffixMinRepulsionAndMinBoundCore
import PostTaoBridge.OddCAscRunSuffixMinBase
import PostTaoBridge.OddCErgodicStoppingLawCore

/-!
# Odd-`c` Remainder Oscillation, Suffix-Minimum `ascRunCount` Floor, & 3-Tier `OddCMinBound` (`#243`)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) upgrades across **every odd `c ≥ 1` with `3 ∤ c`**:

1. **Drop-step remainder oscillation (`odd_c_drop_step_remainder_oscillation`):**
   * `2 ≤ a_t → (c : ℝ) * (2 ^ a_t - 2) / 3 < E t ∧ (2 / 3) * c < E t ∧ (5 / 3) * c < R t`.
   * Infinitely many drop steps along every non-periodic odd-`c` Syracuse orbit (`∀ N, ∃ t ≥ N, 2 ≤ a_t`),
     so `E t > (2 / 3) * c` infinitely often.
   * Two-sided relative-excess equivalence:
     `(c / 3) * ∑' k, (2 ^ a_{N+k} - 2) / (u_{N+k} + c) ≤ E N / (u N + c) ≤ (c * K_c / 3) * ∑' k, ...`.
2. **Suffix-minimum `ascRunCount` Wu-horizon floor (`odd_c_suffix_min_ascRun_log_floor`):**
   Along every sufficiently large strict suffix minimum `N` of any non-periodic odd-`c` orbit,
   `c_run * log(u N / c) ≤ ascRunCount L (shortcutParityWordC c (u N))` inside `#242`'s Wu block.
3. **Full 3-tier `OddCMinBound` finite-`N` natural-density bounds (`odd_c_minbound_tier3_ergodic_rate`):**
   Adds Tier 3 (sharp ergodic stopping-time quasi-polylogarithmic rate from `#238`) alongside `#242`.
-/

namespace PostTaoBridge.OddCSuffixMinAscRunAndRemainderOscillationCore

noncomputable section

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.OddCArchimedeanRemainderBase
open PostTaoBridge.OddCUnconditionalArchimedeanRemainderCore
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCErgodicStoppingLawCore
open PostTaoBridge.OddCSuffixMinRepulsionBase
open PostTaoBridge.OddCSuffixMinRepulsionAndMinBoundCore
open PostTaoBridge.OddCAscRunSuffixMinBase

/-! ## 1. Drop-Step Remainder Floor, Infinite Oscillation, & Two-Sided Excess Equivalence -/

private lemma odd_c_drop_step_floor_and_inf_oscillation
    {c : ℕ} {u : ℕ → ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) (hinj : Function.Injective u)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) :
    (∀ t : ℕ, 2 ≤ oddCSyrExp hstep t →
      (c : ℝ) * ((2 : ℝ) ^ oddCSyrExp hstep t - 2) / 3 < oddCSyrRem c hstep t - (c : ℝ) ∧
      (2 / 3 : ℝ) * (c : ℝ) < oddCSyrRem c hstep t - (c : ℝ) ∧
      (5 / 3 : ℝ) * (c : ℝ) < oddCSyrRem c hstep t) ∧
    (∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧ 2 ≤ oddCSyrExp hstep t ∧
      (2 / 3 : ℝ) * (c : ℝ) < oddCSyrRem c hstep t - (c : ℝ)) := by
  obtain ⟨hR_gt, _, hE_rec, _, _, _, _, _, _, _, _, _⟩ :=
    odd_c_unconditional_archimedean_3R_minus_c_cascade hc_odd hc3 hodd hinj hstep
  have hc_p : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  have hdrop : ∀ t : ℕ, 2 ≤ oddCSyrExp hstep t →
      (c : ℝ) * ((2 : ℝ) ^ oddCSyrExp hstep t - 2) / 3 < oddCSyrRem c hstep t - (c : ℝ) ∧
      (2 / 3 : ℝ) * (c : ℝ) < oddCSyrRem c hstep t - (c : ℝ) ∧
      (5 / 3 : ℝ) * (c : ℝ) < oddCSyrRem c hstep t := by
    intro t ht2
    have hE_pos : 0 < oddCSyrRem c hstep (t + 1) - (c : ℝ) := by linarith [hR_gt (t + 1)]
    have hrec := hE_rec t
    have h1 : (c : ℝ) * ((2 : ℝ) ^ oddCSyrExp hstep t - 2) < 3 * (oddCSyrRem c hstep t - (c : ℝ)) := by
      have : 0 < (2 : ℝ) ^ oddCSyrExp hstep t * (oddCSyrRem c hstep (t + 1) - (c : ℝ)) := by positivity
      linarith
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ oddCSyrExp hstep t - 2 := by
      have : (4 : ℝ) ≤ (2 : ℝ) ^ oddCSyrExp hstep t := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ oddCSyrExp hstep t := by
            exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) ht2
      linarith
    have hlo1 : (c : ℝ) * ((2 : ℝ) ^ oddCSyrExp hstep t - 2) / 3 < oddCSyrRem c hstep t - (c : ℝ) := by linarith
    have hlo2 : (2 / 3 : ℝ) * (c : ℝ) < oddCSyrRem c hstep t - (c : ℝ) := by nlinarith [hc_p, h2, hlo1]
    exact ⟨hlo1, hlo2, by linarith⟩
  have hinf_drop : ∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧ 2 ≤ oddCSyrExp hstep t ∧
      (2 / 3 : ℝ) * (c : ℝ) < oddCSyrRem c hstep t - (c : ℝ) := by
    intro N; by_contra hno; push Not at hno
    have h1_all : ∀ k : ℕ, oddCSyrExp hstep (N + k) = 1 := fun k => by
      have hge1 := (oddCSyrExp_spec hstep (N + k)).1
      by_contra hne1
      have h2 : 2 ≤ oddCSyrExp hstep (N + k) := by omega
      exact (hdrop (N + k) h2).2.1.not_ge (hno (N + k) (by omega) h2)
    have hrel_grow : ∀ k : ℕ, (u (N + k) : ℝ) + (c : ℝ) = ((3 : ℝ) / 2) ^ k * ((u N : ℝ) + (c : ℝ)) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
          have hs := (oddCSyrExp_spec hstep (N + k)).2; rw [h1_all k, pow_one] at hs
          have hsR : 2 * ((u (N + k + 1) : ℝ) + (c : ℝ)) = 3 * ((u (N + k) : ℝ) + (c : ℝ)) := by
            have : 2 * (u (N + k + 1) : ℝ) = 3 * (u (N + k) : ℝ) + (c : ℝ) := by exact_mod_cast hs
            linarith
          rw [show N + (k + 1) = N + k + 1 by omega, pow_succ']
          linarith [ih, hsR]
    have hdvd_all : ∀ k : ℕ, 2 ^ k ∣ (u N + c) := fun k => by
      have hnat : 2 ^ k * (u (N + k) + c) = 3 ^ k * (u N + c) := by
        have hR : (2 : ℝ) ^ k * ((u (N + k) : ℝ) + (c : ℝ)) = (3 : ℝ) ^ k * ((u N : ℝ) + (c : ℝ)) := by
          rw [hrel_grow k, div_pow]; field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]
        exact_mod_cast hR
      exact ((by decide : Nat.Coprime 2 3).pow k k).dvd_of_dvd_mul_left ⟨u (N + k) + c, hnat.symm⟩
    have hle := Nat.le_of_dvd (by omega : 0 < u N + c) (hdvd_all (u N + c))
    linarith [Nat.lt_two_pow_self (n := u N + c)]
  exact ⟨hdrop, hinf_drop⟩

private lemma monotone_telescope_tail_equiv
    {B w : ℕ → ℝ} {α c_const : ℝ}
    (hc_pos : 0 < c_const) (hB_pos : ∀ n, 0 < B n)
    (hB_mono : ∀ n, B n ≤ B (n + 1) ∧ B n < α)
    (hB_tend : Tendsto B atTop (nhds α))
    (hB_diff : ∀ n, B (n + 1) - B n = (c_const / 3) * (B n * w n))
    (hw_nn : ∀ n, 0 ≤ w n) (hw_s : Summable w) :
    ∃ K_c : ℝ, 1 ≤ K_c ∧ ∀ N : ℕ,
      Summable (fun k => w (N + k)) ∧
      (c_const / 3) * (∑' k : ℕ, w (N + k)) ≤ (α - B N) / B N ∧
      (α - B N) / B N ≤ (c_const * K_c / 3) * (∑' k : ℕ, w (N + k)) := by
  have hB_ge : ∀ N k : ℕ, B N ≤ B (N + k) := fun N k => by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [show N + (k + 1) = N + k + 1 by omega]
        exact ih.trans (hB_mono (N + k)).1
  have hB_tel_diff : ∀ N M : ℕ,
      B (N + M) - B N = (c_const / 3) * ∑ k ∈ Finset.range M, B (N + k) * w (N + k) := fun N M => by
    induction M with
    | zero => simp
    | succ M ih =>
        rw [Finset.sum_range_succ, mul_add, show N + (M + 1) = N + M + 1 by omega]
        linarith [ih, hB_diff (N + M)]
  set K_c : ℝ := max 1 (α / B 0)
  have hKc_ge1 : 1 ≤ K_c := le_max_left _ _
  refine ⟨K_c, hKc_ge1, fun N => ?_⟩
  have hwN_s : Summable (fun k => w (N + k)) := hw_s.comp_injective fun a b h => by omega
  have hBN_p : 0 < B N := hB_pos N
  have hpart_lo : ∀ M : ℕ,
      (c_const / 3) * ∑ k ∈ Finset.range M, w (N + k) ≤ (B (N + M) - B N) / B N := fun M => by
    rw [hB_tel_diff N M, le_div_iff₀ hBN_p]
    have hs : ∑ k ∈ Finset.range M, B N * w (N + k) ≤ ∑ k ∈ Finset.range M, B (N + k) * w (N + k) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hB_ge N k) (hw_nn (N + k))
    calc (c_const / 3) * (∑ k ∈ Finset.range M, w (N + k)) * B N
        = (c_const / 3) * ∑ k ∈ Finset.range M, B N * w (N + k) := by
            rw [mul_assoc, mul_comm (∑ k ∈ Finset.range M, w (N + k)) (B N), Finset.mul_sum]
      _ ≤ (c_const / 3) * ∑ k ∈ Finset.range M, B (N + k) * w (N + k) :=
            mul_le_mul_of_nonneg_left hs (by positivity)
  have hpart_hi : ∀ M : ℕ,
      (B (N + M) - B N) / B N ≤ (c_const * K_c / 3) * ∑ k ∈ Finset.range M, w (N + k) := fun M => by
    rw [hB_tel_diff N M, div_le_iff₀ hBN_p]
    have hB_le_Kc : ∀ k : ℕ, B (N + k) ≤ K_c * B N := fun k => by
      have h1 : B (N + k) ≤ α := (hB_mono (N + k)).2.le
      have h2 : α ≤ K_c * B 0 := (div_le_iff₀ (hB_pos 0)).mp (le_max_right _ _)
      have h3 : B 0 ≤ B N := by simpa using hB_ge 0 N
      nlinarith [hKc_ge1]
    have hs : ∑ k ∈ Finset.range M, B (N + k) * w (N + k) ≤
        ∑ k ∈ Finset.range M, K_c * B N * w (N + k) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hB_le_Kc k) (hw_nn (N + k))
    calc (c_const / 3) * ∑ k ∈ Finset.range M, B (N + k) * w (N + k)
        ≤ (c_const / 3) * ∑ k ∈ Finset.range M, K_c * B N * w (N + k) :=
            mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (c_const * K_c / 3) * (∑ k ∈ Finset.range M, w (N + k)) * B N := by
            rw [show (∑ k ∈ Finset.range M, K_c * B N * w (N + k)) =
                (K_c * B N) * ∑ k ∈ Finset.range M, w (N + k) by rw [Finset.mul_sum]]
            ring
  have hBt_shift : Tendsto (fun M : ℕ => (B (N + M) - B N) / B N) atTop (nhds ((α - B N) / B N)) :=
    (((hB_tend.comp (tendsto_add_atTop_nat N)).sub tendsto_const_nhds).div_const (B N)).congr
      fun M => by dsimp [Function.comp_def]; rw [Nat.add_comm]
  have hwt_tend : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, w (N + k)) atTop
      (nhds (∑' k : ℕ, w (N + k))) :=
    hwN_s.hasSum.tendsto_sum_nat
  have hlo : (c_const / 3) * (∑' k : ℕ, w (N + k)) ≤ (α - B N) / B N :=
    le_of_tendsto_of_tendsto (hwt_tend.const_mul _) hBt_shift (Filter.Eventually.of_forall hpart_lo)
  have hhi : (α - B N) / B N ≤ (c_const * K_c / 3) * (∑' k : ℕ, w (N + k)) :=
    le_of_tendsto_of_tendsto hBt_shift (hwt_tend.const_mul _) (Filter.Eventually.of_forall hpart_hi)
  exact ⟨hwN_s, hlo, hhi⟩

private lemma odd_c_excess_two_sided_tail_equiv
    {c : ℕ} {u : ℕ → ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) (hinj : Function.Injective u)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) :
    ∃ K_c : ℝ, 1 ≤ K_c ∧ ∀ N : ℕ,
      let w : ℕ → ℝ := fun k => ((2 : ℝ) ^ oddCSyrExp hstep (N + k) - 2) / ((u (N + k) : ℝ) + (c : ℝ))
      Summable w ∧
      ((c : ℝ) / 3) * (∑' k : ℕ, w k) ≤ (oddCSyrRem c hstep N - (c : ℝ)) / ((u N : ℝ) + (c : ℝ)) ∧
      (oddCSyrRem c hstep N - (c : ℝ)) / ((u N : ℝ) + (c : ℝ)) ≤ ((c : ℝ) * K_c / 3) * (∑' k : ℕ, w k) := by
  obtain ⟨_, _, _, _, hB_diff, hB_mono, hB_tend, _, _, hw_summ, _, _⟩ :=
    odd_c_unconditional_archimedean_3R_minus_c_cascade hc_odd hc3 hodd hinj hstep
  have hc_p : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  let B : ℕ → ℝ := fun m => (2 : ℝ) ^ oddCSyrSum hstep m * ((u m : ℝ) + (c : ℝ)) / (3 : ℝ) ^ m
  let w : ℕ → ℝ := fun m => ((2 : ℝ) ^ oddCSyrExp hstep m - 2) / ((u m : ℝ) + (c : ℝ))
  have hB_pos : ∀ m : ℕ, 0 < B m := fun m =>
    div_pos (mul_pos (by positivity) (by positivity)) (by positivity)
  have hB_diff_factored : ∀ n : ℕ, B (n + 1) - B n = ((c : ℝ) / 3) * (B n * w n) := fun n => by
    have hd := hB_diff n
    dsimp only [B, w] at hd ⊢
    refine hd.trans ?_
    rw [pow_succ]
    field_simp [(by positivity : (u n : ℝ) + (c : ℝ) ≠ 0), (by positivity : (3 : ℝ) ^ n ≠ 0)]
  have hw_nn : ∀ n : ℕ, 0 ≤ w n := fun n => div_nonneg (by
    have h1 := (oddCSyrExp_spec hstep n).1
    have : (2 : ℝ) ≤ (2 : ℝ) ^ oddCSyrExp hstep n := by
      exact_mod_cast (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) h1 : 2 ≤ 2 ^ oddCSyrExp hstep n)
    linarith) (by positivity)
  have hEN_eq : ∀ N : ℕ, (oddCSyrRem c hstep N - (c : ℝ)) / ((u N : ℝ) + (c : ℝ)) =
      (oddCSyrAlpha c hstep - B N) / B N := fun N => by
    have hBN_ne := (hB_pos N).ne'
    have hu_ne : (u N : ℝ) + (c : ℝ) ≠ 0 := by positivity
    have hR_eq : oddCSyrRem c hstep N = oddCSyrAlpha c hstep * ((u N : ℝ) + (c : ℝ)) / B N - (u N : ℝ) := by
      unfold oddCSyrRem oddCSyrAlpha
      dsimp only [B]
      field_simp [hu_ne, (by positivity : (2 : ℝ) ^ oddCSyrSum hstep N ≠ 0), (by positivity : (3 : ℝ) ^ N ≠ 0)]
    rw [hR_eq]; field_simp [hu_ne, hBN_ne]; ring
  obtain ⟨K_c, hKc_ge1, hbound⟩ := monotone_telescope_tail_equiv
    hc_p hB_pos hB_mono hB_tend hB_diff_factored hw_nn hw_summ.1
  refine ⟨K_c, hKc_ge1, fun N => ?_⟩
  rw [hEN_eq N]
  exact hbound N

/-- **Unconditional Odd-`c` Drop-Step Remainder Oscillation & Two-Sided Excess Equivalence (`0` Axioms).** -/
theorem odd_c_drop_step_remainder_oscillation
    {c : ℕ} {u : ℕ → ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) (hinj : Function.Injective u)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) :
    let R := oddCSyrRem c hstep
    let E : ℕ → ℝ := fun t => R t - (c : ℝ)
    (∀ t : ℕ, 2 ≤ oddCSyrExp hstep t →
      (c : ℝ) * ((2 : ℝ) ^ oddCSyrExp hstep t - 2) / 3 < E t ∧
      (2 / 3 : ℝ) * (c : ℝ) < E t ∧
      (5 / 3 : ℝ) * (c : ℝ) < R t) ∧
    (∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧ 2 ≤ oddCSyrExp hstep t ∧ (2 / 3 : ℝ) * (c : ℝ) < E t) ∧
    (∃ K_c : ℝ, 1 ≤ K_c ∧ ∀ N : ℕ,
      let w : ℕ → ℝ := fun k => ((2 : ℝ) ^ oddCSyrExp hstep (N + k) - 2) / ((u (N + k) : ℝ) + (c : ℝ))
      Summable w ∧
      ((c : ℝ) / 3) * (∑' k : ℕ, w k) ≤ E N / ((u N : ℝ) + (c : ℝ)) ∧
      E N / ((u N : ℝ) + (c : ℝ)) ≤ ((c : ℝ) * K_c / 3) * (∑' k : ℕ, w k)) :=
  let h1 := odd_c_drop_step_floor_and_inf_oscillation hc_pos hc_odd hc3 hodd hinj hstep
  ⟨h1.1, h1.2, odd_c_excess_two_sided_tail_equiv hc_pos hc_odd hc3 hodd hinj hstep⟩

/-! ## 2. Odd-`c` Suffix-Minimum `ascRunCount` Wu-Horizon Floor -/

/-- **Unconditional Odd-`c` Suffix-Minimum `ascRunCount` Logarithmic Floor (`0` Axioms):**
Along every sufficiently large strict suffix minimum `N` of any non-periodic odd-`c` Syracuse
orbit, `c_run * log(u N / c) ≤ ascRunCount L (shortcutParityWordC c (u N))` inside `#242`'s
Wu-horizon block `L = ⌊(u N / (2 * C_wu * c))^(1/10)⌋₊`. -/
theorem odd_c_suffix_min_ascRun_log_floor :
    ∃ (C_wu c_run : ℝ), 0 < C_wu ∧ 0 < c_run ∧
      ∀ {c : ℕ} {u : ℕ → ℕ}, 1 ≤ c → c % 2 = 1 →
        (∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) →
        ∀ (_hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c),
        ∃ M₁ : ℕ, 4 ≤ M₁ ∧ ∀ {N : ℕ}, M₁ * c ≤ u N →
          (∀ M : ℕ, N < M → u N ≤ u M) →
          let L : ℕ := Nat.floor (((u N : ℝ) / (2 * C_wu * (c : ℝ))) ^ ((1 : ℝ) / 10))
          1 ≤ L ∧ c_run * Real.log ((u N : ℝ) / (c : ℝ)) ≤
            (ascRunCount L (shortcutParityWordC c (u N)) : ℝ) := by
  obtain ⟨C_wu, _, hCwu_pos, _, _⟩ := unconditional_odd_c_wu_kappa9_ballot_horizon_and_repulsion
  have hlog_b : 0 < Real.log ascRunBase := Real.log_pos (by unfold ascRunBase; norm_num)
  set c_run : ℝ := 1 / (80 * Real.log ascRunBase)
  refine ⟨C_wu, c_run, hCwu_pos, by positivity, fun {c u} hc_pos hc_odd hodd hstep => ?_⟩
  have hc_p : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Pick `M₁` large enough so `L ≥ 4` and `(1/20) log(u_N / c) ≥ log(40 * (log₂ u_N + 2))`.
  have ht_ev : ∀ᶠ x : ℝ in atTop,
      4 ≤ (x / (2 * C_wu)) ^ ((1 : ℝ) / 10) ∧
      Real.log (40 * (Real.log (x * (c : ℝ)) / Real.log 2 + 2)) ≤ (1 / 20 : ℝ) * Real.log x := by
    have h1 : ∀ᶠ x : ℝ in atTop, 4 ≤ (x / (2 * C_wu)) ^ ((1 : ℝ) / 10) := by
      refine Filter.eventually_atTop.mpr ⟨2 * C_wu * 4 ^ 10, fun x hx => ?_⟩
      have hd : (4 : ℝ) ^ (10 : ℕ) ≤ x / (2 * C_wu) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hr := Real.rpow_le_rpow (by positivity) hd (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [← Real.rpow_natCast (4 : ℝ) 10, ← Real.rpow_mul (by norm_num)] at hr
      norm_num at hr; exact hr
    have h2 : Tendsto (fun x : ℝ => Real.log (40 * (Real.log (x * (c : ℝ)) / Real.log 2 + 2)) / Real.log x)
        atTop (nhds 0) := by
      have hlim0 : Tendsto (fun x : ℝ => (40 : ℝ) / Real.sqrt (Real.log x)) atTop (nhds 0) :=
        Filter.Tendsto.div_atTop tendsto_const_nhds
          (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
      refine squeeze_zero'
        (Filter.eventually_atTop.mpr ⟨2, fun x hx => div_nonneg
          (Real.log_nonneg (by
            have : 0 ≤ Real.log (x * (c : ℝ)) := Real.log_nonneg (by nlinarith [show (1 : ℝ) ≤ (c : ℝ) by exact_mod_cast hc_pos])
            linarith [div_nonneg this hl2.le]))
          (Real.log_nonneg (by linarith))⟩)
        (Filter.eventually_atTop.mpr ⟨max 2 (Real.exp (20 * (Real.log (c : ℝ) + 4))), fun x hx => ?_⟩)
        hlim0
      have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
      have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
      have hlogx_ge : 20 * (Real.log (c : ℝ) + 4) ≤ Real.log x := by
        have := Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hx)
        rwa [Real.log_exp] at this
      have harg_le : 40 * (Real.log (x * (c : ℝ)) / Real.log 2 + 2) ≤ 200 * Real.log x := by
        rw [Real.log_mul (by linarith) hc_p.ne']
        have hinv2 : (1 : ℝ) / Real.log 2 ≤ 2 := by
          rw [div_le_iff₀ hl2]
          have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
          rw [one_div, Real.log_inv] at h
          linarith
        have h1x : Real.log x / Real.log 2 ≤ 2 * Real.log x := by
          calc Real.log x / Real.log 2 = Real.log x * (1 / Real.log 2) := by ring
            _ ≤ Real.log x * 2 := mul_le_mul_of_nonneg_left hinv2 hlogx_pos.le
            _ = 2 * Real.log x := by ring
        have h1c : Real.log (c : ℝ) / Real.log 2 ≤ 2 * Real.log (c : ℝ) := by
          calc Real.log (c : ℝ) / Real.log 2 = Real.log (c : ℝ) * (1 / Real.log 2) := by ring
            _ ≤ Real.log (c : ℝ) * 2 := mul_le_mul_of_nonneg_left hinv2 (Real.log_nonneg (by exact_mod_cast hc_pos))
            _ = 2 * Real.log (c : ℝ) := by ring
        rw [add_div]
        linarith [h1x, h1c, hlogx_ge]
      have hsqrt_le : Real.log (200 * Real.log x) ≤ 40 * Real.sqrt (Real.log x) := by
        have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlogx_pos)
        have h200 : Real.log 200 ≤ 20 := by
          have : Real.log (200 : ℝ) ≤ 200 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
          -- Use `200 < 2^8` and `log 2 ≤ 1`.
          have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hlt200 : (200 : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ) := by norm_num
          have hlg := Real.log_le_log (by norm_num) hlt200
          rw [Real.log_pow] at hlg; push_cast at hlg; linarith
        have hsp : Real.log (200 * Real.log x) = Real.log 200 + 2 * Real.log (Real.sqrt (Real.log x)) := by
          rw [Real.log_mul (by norm_num) hlogx_pos.ne']
          congr 1
          have hsq : Real.log x = (Real.sqrt (Real.log x)) ^ (2 : ℕ) := (Real.sq_sqrt hlogx_pos.le).symm
          conv_lhs => rw [hsq]
          rw [Real.log_pow]; push_cast; rfl
        have hsg : 1 ≤ Real.sqrt (Real.log x) := by
          have h1log : 1 ≤ Real.log x := by linarith [Real.log_nonneg (by exact_mod_cast hc_pos : (1 : ℝ) ≤ (c : ℝ))]
          exact (Real.sqrt_one.symm ▸ Real.sqrt_le_sqrt h1log)
        linarith
      have htop : Real.log (40 * (Real.log (x * (c : ℝ)) / Real.log 2 + 2)) ≤ 40 * Real.sqrt (Real.log x) :=
        (Real.log_le_log (by
          have : 0 ≤ Real.log (x * (c : ℝ)) :=
            Real.log_nonneg (by nlinarith [show (1 : ℝ) ≤ (c : ℝ) by exact_mod_cast hc_pos])
          linarith [div_nonneg this hl2.le]) harg_le).trans hsqrt_le
      calc Real.log (40 * (Real.log (x * (c : ℝ)) / Real.log 2 + 2)) / Real.log x
          ≤ (40 * Real.sqrt (Real.log x)) / Real.log x := div_le_div_of_nonneg_right htop hlogx_pos.le
        _ = 40 / Real.sqrt (Real.log x) := by
            have hsr := Real.sqrt_pos.mpr hlogx_pos
            field_simp [hsr.ne', hlogx_pos.ne']; rw [Real.sq_sqrt hlogx_pos.le]
    have h2' := (h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20))).mono fun x hx => hx
    have hgt1 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) < x := Filter.eventually_atTop.mpr ⟨2, fun x hx => by linarith⟩
    refine (h1.and (hgt1.and h2')).mono ?_
    rintro x ⟨h1x, hx1, h2x⟩
    exact ⟨h1x, ((div_lt_iff₀ (Real.log_pos hx1)).mp h2x).le⟩
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp ht_ev
  set M₁ : ℕ := max 4 (max (Nat.ceil X₀) (Nat.ceil ((2 * (2 * C_wu) ^ ((1 : ℝ) / 10)) ^ (40 : ℕ) + 1)))
  refine ⟨M₁, le_max_left _ _, fun {N} hM1 hmin => ?_⟩
  set L : ℕ := Nat.floor (((u N : ℝ) / (2 * C_wu * (c : ℝ))) ^ ((1 : ℝ) / 10))
  set x : ℝ := (u N : ℝ) / (c : ℝ)
  have hx_ge_M1 : (M₁ : ℝ) ≤ x := by
    dsimp [x]; rw [le_div_iff₀ hc_p]; exact_mod_cast hM1
  have hx_ge_X0 : X₀ ≤ x := (Nat.le_ceil X₀).trans
    ((by exact_mod_cast (le_trans (le_max_left _ _) (le_max_right 4 _)) : (Nat.ceil X₀ : ℝ) ≤ (M₁ : ℝ)).trans hx_ge_M1)
  have ⟨hL_r, hlog_cap⟩ := hX₀ x hx_ge_X0
  have hL_ge4 : 4 ≤ L := Nat.le_floor (by
    simpa [x, div_div, mul_assoc, mul_comm, mul_left_comm] using hL_r)
  have huN_ge3c : 3 * c ≤ u N := by
    have : 4 * c ≤ M₁ * c := Nat.mul_le_mul_right c (le_max_left _ _); omega
  have hstay : ∀ t ≤ L, 3 * c ≤ Nat.iterate (collatzShortcutC c) t (u N) := by
    -- Every shortcut iterate along the orbit starting at `u N` stays `≥ u N ≥ 3 * c` by `hmin`!
    have hiter_mem : ∀ t : ℕ, ∃ k e : ℕ,
        Nat.iterate (collatzShortcutC c) t (u N) = 2 ^ e * u (N + k) := fun t => by
      induction t with
      | zero => exact ⟨0, 0, by simp [Nat.iterate]⟩
      | succ t ih =>
          rcases ih with ⟨k, e, heq⟩
          rw [Function.iterate_succ_apply', heq]
          rcases e with _ | e
          · rw [pow_zero, one_mul]
            obtain ⟨a, ha1, hstep_eq⟩ := hstep (N + k)
            refine ⟨k + 1, a - 1, ?_⟩
            unfold collatzShortcutC
            simp only [show u (N + k) % 2 ≠ 0 by have := (hodd (N + k)).2; omega, ↓reduceIte]
            have hpa : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha1]
            rw [show N + (k + 1) = N + k + 1 by omega, ← hstep_eq, hpa, mul_assoc,
              Nat.mul_div_cancel_left _ (by decide)]
          · refine ⟨k, e, ?_⟩
            unfold collatzShortcutC
            have hpow : 2 ^ (e + 1) * u (N + k) = 2 * (2 ^ e * u (N + k)) := by rw [pow_succ', mul_assoc]
            have hev : (2 ^ (e + 1) * u (N + k)) % 2 = 0 := by rw [hpow]; omega
            simp only [hev, ↓reduceIte]; rw [hpow, Nat.mul_div_cancel_left _ (by decide)]
    intro t _
    rcases hiter_mem t with ⟨k, e, heq⟩
    rw [heq]
    have hge : u N ≤ u (N + k) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · exact hmin (N + k) (by omega)
    have h1p : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by decide)
    exact huN_ge3c.trans (hge.trans (Nat.le_mul_of_pos_left _ (by omega)))
  have hbd := odd_c_step_horizon_le_of_ascRun hc_pos hc_odd L (u N) huN_ge3c hstay
  have hlog_xc_eq : x * (c : ℝ) = (u N : ℝ) := div_mul_cancel₀ _ hc_p.ne'
  rw [hlog_xc_eq] at hlog_cap
  have hL_lb : (1 / 2 : ℝ) * (x / (2 * C_wu)) ^ ((1 : ℝ) / 10) ≤ (L : ℝ) := by
    have hfeq : ((u N : ℝ) / (2 * C_wu * (c : ℝ))) = x / (2 * C_wu) := by dsimp [x]; field_simp [hc_p.ne']
    have hfl : (x / (2 * C_wu)) ^ ((1 : ℝ) / 10) < (L : ℝ) + 1 := by
      dsimp [L]; rw [hfeq]; exact Nat.lt_floor_add_one _
    linarith [hL_r, hfl]
  have hlog_L_lb : (1 / 10 : ℝ) * Real.log x - Real.log (2 * (2 * C_wu) ^ ((1 : ℝ) / 10)) ≤ Real.log (L : ℝ) := by
    have hx_pos : 0 < x := by
      have : (4 : ℝ) ≤ x := (by exact_mod_cast (le_max_left 4 _) : (4 : ℝ) ≤ M₁).trans hx_ge_M1
      linarith
    have hl := Real.log_le_log (by positivity) hL_lb
    rw [Real.log_mul (by norm_num) (by positivity),
      Real.log_rpow (by positivity), Real.log_div hx_pos.ne' (by positivity)] at hl
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by positivity)]
    have h12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    linarith
  -- Actually ensure `Real.log (2 * (2 * C_wu)^(1/10)) ≤ (1/40) * Real.log x` by using the simpler `L`-bound directly!
  have hlog_L_raw : Real.log (L : ℝ) ≤
      Real.log (40 * (Real.log (u N : ℝ) / Real.log 2 + 2)) +
        (ascRunCount L (shortcutParityWordC c (u N)) : ℝ) * Real.log ascRunBase := by
    have hl := Real.log_le_log (by exact_mod_cast (by omega : 0 < L)) hbd
    rwa [Real.log_mul (by positivity) (pow_ne_zero _ (by unfold ascRunBase; norm_num)), Real.log_pow] at hl
  have h1 : (1 / 40 : ℝ) * Real.log x ≤ Real.log (L : ℝ) - (1 / 20 : ℝ) * Real.log x := by
    have hceil_le : (Nat.ceil ((2 * (2 * C_wu) ^ ((1 : ℝ) / 10)) ^ (40 : ℕ) + 1) : ℝ) ≤ (M₁ : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) (le_max_right 4 _)
    have hK_ge : (2 * (2 * C_wu) ^ ((1 : ℝ) / 10)) ^ (40 : ℕ) ≤ x :=
      (by linarith [Nat.le_ceil ((2 * (2 * C_wu) ^ ((1 : ℝ) / 10)) ^ (40 : ℕ) + 1)] :
        (2 * (2 * C_wu) ^ ((1 : ℝ) / 10)) ^ (40 : ℕ) ≤
          (Nat.ceil ((2 * (2 * C_wu) ^ ((1 : ℝ) / 10)) ^ (40 : ℕ) + 1) : ℝ)).trans
        (hceil_le.trans hx_ge_M1)
    have hlog_const : Real.log (2 * (2 * C_wu) ^ ((1 : ℝ) / 10)) ≤ (1 / 40 : ℝ) * Real.log x := by
      have hl := Real.log_le_log (by positivity) hK_ge
      rw [Real.log_pow, show ((40 : ℕ) : ℝ) = 40 by norm_num] at hl; linarith
    linarith [hlog_L_lb, hlog_const]
  refine ⟨by omega, ?_⟩
  have hmul : (1 / 40 : ℝ) * Real.log x ≤ (ascRunCount L (shortcutParityWordC c (u N)) : ℝ) * Real.log ascRunBase := by
    linarith [h1, hlog_L_raw, hlog_cap]
  dsimp [c_run]; rw [show (1 / (80 * Real.log ascRunBase) : ℝ) * Real.log x =
    ((1 / 80 : ℝ) * Real.log x) / Real.log ascRunBase by ring, div_le_iff₀ hlog_b]
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by
    have : (4 : ℝ) ≤ x := (by exact_mod_cast (le_max_left 4 _) : (4 : ℝ) ≤ M₁).trans hx_ge_M1
    linarith)
  linarith [hmul]

/-! ## 3. Full 3-Tier `OddCMinBound` Finite-`N` Natural-Density Rates -/

/-- **Tier-3 Sharp Ergodic Stopping-Time Finite-`N` Rate on `OddCMinBound` (`0` Axioms).** -/
theorem odd_c_minbound_tier3_ergodic_rate :
    ∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      ∃ (C_eps : ℝ) (N₀ : ℕ), 0 < C_eps ∧ 2 ^ 128 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        natDensity {n : ℕ | OddCMinBound c
            (Nat.floor (Real.exp (C_eps * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ)))) n} N ≤
          3 * (2 : ℝ) ^ (-((Nat.log 2 (Nat.log 2 N) : ℕ) ^ 2 : ℤ)) := by
  intro c hc hc3
  obtain ⟨C_eps, hC_pos, hrate⟩ :=
    unconditional_odd_c_exact_ergodic_stopping_upper_bound 1 one_pos
  have hbd := (hrate c hc hc3).2.2.2.2
  refine ⟨C_eps, max (2 ^ 128) (2 ^ (2 * oddCMinShell c)), hC_pos, le_max_left _ _, fun N hN => ?_⟩
  let f : ℕ → ℝ := fun n => Real.exp (C_eps * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))
  let τ : ℕ → ℕ := fun n => Nat.floor ((2 / (2 - Real.log 3 / Real.log 2) + 1) * (Nat.log 2 n : ℝ))
  let E_ε : Set ℕ := {n : ℕ | 1 ≤ n ∧ ∀ t ≤ τ n, f n < ((Nat.iterate (collatzShortcutC c) t n : ℕ) : ℝ)}
  have hsub : {n : ℕ | OddCMinBound c (Nat.floor (f n)) n} ⊆ E_ε := fun n ⟨hn1, hall⟩ =>
    ⟨hn1, fun t _ => (Nat.lt_floor_add_one (f n)).trans_le (by exact_mod_cast hall t)⟩
  have hmono : natDensity {n : ℕ | OddCMinBound c (Nat.floor (f n)) n} N ≤ natDensity E_ε N := by
    unfold natDensity; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card fun n hn => by
      simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hsub hn.2⟩
  refine hmono.trans ?_
  have hbdN := hbd N hN
  have hrw : (2 : ℝ) ^ (-(((Nat.log 2 (Nat.log 2 N)) ^ 2 : ℕ) : ℝ)) =
      (2 : ℝ) ^ (-((Nat.log 2 (Nat.log 2 N) : ℕ) ^ 2 : ℤ)) := by
    rw [← Real.rpow_intCast]; push_cast; rfl
  rw [hrw] at hbdN
  exact hbdN

/-! ## 4. Principal Declaration `#243` (`0` Axioms, Honest Scope) -/

/-- **Principal Declaration `#243` (`0` Axioms, Honest Scope).** -/
theorem odd_c_suffix_min_ascRun_remainder_oscillation_and_minbound_core :
    (∀ {c : ℕ} {u : ℕ → ℕ}, 1 ≤ c → c % 2 = 1 → c % 3 ≠ 0 →
      (∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) → Function.Injective u →
      ∀ (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c),
      let R := oddCSyrRem c hstep
      let E : ℕ → ℝ := fun t => R t - (c : ℝ)
      (∀ t : ℕ, 2 ≤ oddCSyrExp hstep t →
        (c : ℝ) * ((2 : ℝ) ^ oddCSyrExp hstep t - 2) / 3 < E t ∧
        (2 / 3 : ℝ) * (c : ℝ) < E t ∧
        (5 / 3 : ℝ) * (c : ℝ) < R t) ∧
      (∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧ 2 ≤ oddCSyrExp hstep t ∧ (2 / 3 : ℝ) * (c : ℝ) < E t) ∧
      (∃ K_c : ℝ, 1 ≤ K_c ∧ ∀ N : ℕ,
        let w : ℕ → ℝ := fun k => ((2 : ℝ) ^ oddCSyrExp hstep (N + k) - 2) / ((u (N + k) : ℝ) + (c : ℝ))
        Summable w ∧
        ((c : ℝ) / 3) * (∑' k : ℕ, w k) ≤ E N / ((u N : ℝ) + (c : ℝ)) ∧
        E N / ((u N : ℝ) + (c : ℝ)) ≤ ((c : ℝ) * K_c / 3) * (∑' k : ℕ, w k))) ∧
    (∃ (C_wu c_run : ℝ), 0 < C_wu ∧ 0 < c_run ∧
      ∀ {c : ℕ} {u : ℕ → ℕ}, 1 ≤ c → c % 2 = 1 →
        (∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) →
        ∀ (_hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c),
        ∃ M₁ : ℕ, 4 ≤ M₁ ∧ ∀ {N : ℕ}, M₁ * c ≤ u N →
          (∀ M : ℕ, N < M → u N ≤ u M) →
          let L : ℕ := Nat.floor (((u N : ℝ) / (2 * C_wu * (c : ℝ))) ^ ((1 : ℝ) / 10))
          1 ≤ L ∧ c_run * Real.log ((u N : ℝ) / (c : ℝ)) ≤
            (ascRunCount L (shortcutParityWordC c (u N)) : ℝ)) ∧
    (∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      ∃ (C_eps : ℝ) (N₀ : ℕ), 0 < C_eps ∧ 2 ^ 128 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        natDensity {n : ℕ | OddCMinBound c
            (Nat.floor (Real.exp (C_eps * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ)))) n} N ≤
          3 * (2 : ℝ) ^ (-((Nat.log 2 (Nat.log 2 N) : ℕ) ^ 2 : ℤ))) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun hc hco hc3 hodd hinj _hstep => odd_c_drop_step_remainder_oscillation hc hco hc3 hodd hinj _hstep,
   odd_c_suffix_min_ascRun_log_floor,
   odd_c_minbound_tier3_ergodic_rate,
   ⟨false, rfl⟩⟩

end

end PostTaoBridge.OddCSuffixMinAscRunAndRemainderOscillationCore

/- APAF Bioinformatics | OddCSuffixMinAscRunAndRemainderOscillationCore.lean | Approved | 2026-12-24 -/
