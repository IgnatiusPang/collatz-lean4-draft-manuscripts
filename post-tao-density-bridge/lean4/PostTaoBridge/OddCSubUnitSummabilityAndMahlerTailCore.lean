/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PostTaoBridge.OddCSubUnitEntropyBootstrapBase
import PostTaoBridge.OddCNonperiodicHarmonicConvergenceCore
import PostTaoBridge.OddCUnconditionalArchimedeanRemainderCore
import PostTaoBridge.OddCSuffixMinRepulsionBase

/-!
# Odd-`c` Sub-Unit Power Summability, Mahler `o(u_N^{-1/20})` Tail, & `S^{20/19}` Cycle Floor (`#244`)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) sub-unit upgrades across **every odd `c ≥ 1`**
(and odd `c ≥ 1, 3 ∤ c` where Mahler remainder / Syracuse `#241` applies):

1. **Sub-unit shortcut & Syracuse orbit power summability (`unconditional_odd_c_nonperiodic_rpow_summable`):**
   `∑_n 1 / (collatzShortcutC c^[n] x₀)^σ ≤ C_σ` and `∑_t 1 / (u t)^σ ≤ C_σ` for every
   `σ > binaryEntropyC (log 2 / log 3)` (instantiated at `σ = 19 / 20`).
2. **Quantitative `O(u_N^{-(1-σ)})` / `o(u_N^{-(1-σ)})` suffix-minimum harmonic tail & Mahler
   relative-excess decay (`unconditional_odd_c_suffix_min_power_tail_and_mahler_excess`):**
   Upgrades `#241`/`#243` from `o(1)` to `o(u_N^{-1/20})` relative Mahler excess.
3. **Zero-Diophantine logarithmic ballot-cone horizon (`unconditional_odd_c_zero_diophantine_ballot_cone`):**
   `3 ^ K < (3 / (2 * c * C_σ)) * (u N)^(1 - σ) → 2 ^ oddCSyrDeltaS hstep N K < 3 ^ K`.
4. **Periodic cycle `σ`-sum, cycle log-gap, bounded-excursion `Seam2A` super-linear floor
   `((3 / (4 * C_σ))^(1/σ) / 35) * S^(1/σ) ≤ x_min`, and explicit `3x + 5` witnesses (`1, 19, 23`).**
5. **Principal Declaration `#244`:** `odd_c_sub_unit_summability_mahler_tail_and_cycle_floor_core`.
-/

namespace PostTaoBridge.OddCSubUnitSummabilityAndMahlerTailCore

noncomputable section

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCSubUnitEntropyBootstrapBase
open PostTaoBridge.OddCNonperiodicHarmonicConvergenceCore
open PostTaoBridge.OddCArchimedeanRemainderBase
open PostTaoBridge.OddCUnconditionalArchimedeanRemainderCore
open PostTaoBridge.OddCSuffixMinRepulsionBase

/-! ## 1. Sub-Unit Shortcut & Syracuse Orbit Power Summability -/

/-- Unconditional sub-unit power summability for every nonperiodic odd-`c` shortcut and Syracuse orbit. -/
theorem unconditional_odd_c_nonperiodic_rpow_summable {c : ℕ} (hc_odd : c % 2 = 1) {σ : ℝ}
    (hσ : binaryEntropyC (Real.log 2 / Real.log 3) < σ) :
    ∃ C_σ : ℝ, 0 < C_σ ∧
      (∀ {x₀ : ℕ}, 1 ≤ x₀ → Function.Injective (fun n : ℕ => (collatzShortcutC c)^[n] x₀) →
        Summable (fun n : ℕ => (1 : ℝ) / ((collatzShortcutC c)^[n] x₀ : ℝ) ^ σ) ∧
        ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 : ℝ) / ((collatzShortcutC c)^[n] x₀ : ℝ) ^ σ ≤ C_σ) ∧
      (∀ {u : ℕ → ℕ}, (∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) → Function.Injective u →
        (∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) →
        Summable (fun t : ℕ => (1 : ℝ) / (u t : ℝ) ^ σ) ∧
        ∀ N : ℕ, ∑ t ∈ Finset.range N, (1 : ℝ) / (u t : ℝ) ^ σ ≤ C_σ) := by
  obtain ⟨C_σ, hCσ_pos, hseq⟩ := forward_invariant_inj_rpow_summable_odd_c hc_odd hσ
  have hsc : ∀ {x₀ : ℕ}, 1 ≤ x₀ → Function.Injective (fun n : ℕ => (collatzShortcutC c)^[n] x₀) →
      Summable (fun n : ℕ => (1 : ℝ) / ((collatzShortcutC c)^[n] x₀ : ℝ) ^ σ) ∧
      ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 : ℝ) / ((collatzShortcutC c)^[n] x₀ : ℝ) ^ σ ≤ C_σ := by
    intro x₀ hx hinj
    let A : Set ℕ := Set.range (fun n : ℕ => (collatzShortcutC c)^[n] x₀)
    refine hseq A ?_ ?_ ?_ (fun n => (collatzShortcutC c)^[n] x₀) (fun n => ⟨n, rfl⟩) hinj
    · rintro _ ⟨n, rfl⟩; exact collatzShortcutC_iterate_pos c n hx
    · rintro _ ⟨n, rfl⟩; exact ⟨n + 1, Function.iterate_succ_apply' _ n x₀⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ heq
      have heq' : (collatzShortcutC c)^[a + 1] x₀ = (collatzShortcutC c)^[b + 1] x₀ := by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq]
      have hab : a = b := by have := hinj heq'; omega
      subst hab; rfl
  refine ⟨C_σ, hCσ_pos, hsc, ?_⟩
  intro u hodd hinj hstep
  obtain ⟨idx, hstrict, hemb, hinj_sc⟩ := syracuse_orbit_embeds_strictMono_into_shortcut_odd_c hodd hinj hstep
  have hsc_u := hsc (hodd 0).1 hinj_sc
  have hsum_u : Summable (fun t : ℕ => (1 : ℝ) / (u t : ℝ) ^ σ) := by
    have hcomp := hsc_u.1.comp_injective hstrict.injective
    exact hcomp.congr fun t => by simp [Function.comp_apply, hemb t]
  have hbd_u : ∀ N : ℕ, ∑ t ∈ Finset.range N, (1 : ℝ) / (u t : ℝ) ^ σ ≤ C_σ := fun N => by
    let M := (Finset.range N).sup idx + 1
    have hsub : (Finset.range N).image idx ⊆ Finset.range M := fun k hk => by
      rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := idx) ht))
    calc ∑ t ∈ Finset.range N, (1 : ℝ) / (u t : ℝ) ^ σ
        = ∑ t ∈ Finset.range N, (1 : ℝ) / ((collatzShortcutC c)^[idx t] (u 0) : ℝ) ^ σ :=
            Finset.sum_congr rfl fun t _ => by rw [hemb t]
      _ = ∑ k ∈ (Finset.range N).image idx, (1 : ℝ) / ((collatzShortcutC c)^[k] (u 0) : ℝ) ^ σ :=
            (Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / ((collatzShortcutC c)^[k] (u 0) : ℝ) ^ σ)
              fun _ _ _ _ heq => hstrict.injective heq).symm
      _ ≤ ∑ k ∈ Finset.range M, (1 : ℝ) / ((collatzShortcutC c)^[k] (u 0) : ℝ) ^ σ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ C_σ := hsc_u.2 M
  exact ⟨hsum_u, hbd_u⟩

/-! ## 2. Suffix-Minimum `O(u_N^{-(1-σ)})` / `o(u_N^{-(1-σ)})` Harmonic & Mahler Tail -/

private lemma tail_tsum_split_c {f : ℕ → ℝ} (hf : Summable f) (N : ℕ) :
    ∑' t : ℕ, f t = (∑ t ∈ Finset.range N, f t) + ∑' k : ℕ, f (N + k) := by
  have := (hf.sum_add_tsum_nat_add N).symm
  simpa only [add_comm N] using this

private lemma odd_c_tail_formula_pub {c : ℕ} {u : ℕ → ℕ}
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c)
    (hsum : Summable (oddCSyrRatioTerm hstep)) (N : ℕ) :
    oddCSyrRem c hstep N =
      ((c : ℝ) / 3) * ((3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N) *
        ∑' k : ℕ, oddCSyrRatioTerm hstep (N + k) := by
  have hts := tail_tsum_split_c hsum N
  have haff := odd_c_affine_sum_identity hstep N
  unfold oddCSyrRem oddCSyrAlpha
  have h2S : (2 : ℝ) ^ oddCSyrSum hstep N ≠ 0 := by positivity
  have h3N : (3 : ℝ) ^ N ≠ 0 := by positivity
  have hsub : ((u 0 : ℝ) + ((c : ℝ) / 3) * ∑' t : ℕ, oddCSyrRatioTerm hstep t) -
      (2 : ℝ) ^ oddCSyrSum hstep N * (u N : ℝ) / (3 : ℝ) ^ N =
      ((c : ℝ) / 3) * ∑' k : ℕ, oddCSyrRatioTerm hstep (N + k) := by
    rw [haff, hts]; ring
  calc ((u 0 : ℝ) + ((c : ℝ) / 3) * ∑' t : ℕ, oddCSyrRatioTerm hstep t) *
        ((3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N) - (u N : ℝ)
      = (((u 0 : ℝ) + ((c : ℝ) / 3) * ∑' t : ℕ, oddCSyrRatioTerm hstep t) -
          (2 : ℝ) ^ oddCSyrSum hstep N * (u N : ℝ) / (3 : ℝ) ^ N) *
          ((3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N) := by field_simp [h2S, h3N]
    _ = ((c : ℝ) / 3) * ((3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N) *
          ∑' k : ℕ, oddCSyrRatioTerm hstep (N + k) := by rw [hsub]; ring

private lemma carry_tail_prod_le_exp {c : ℕ} {u : ℕ → ℕ}
    (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) {C_σ σ : ℝ} (_hσ_nn : 0 ≤ σ)
    (hser : ∀ M : ℕ, ∑ t ∈ Finset.range M, (1 : ℝ) / (u t : ℝ) ^ σ ≤ C_σ)
    (hσ1 : σ ≤ 1) (N k : ℕ) :
    ∏ j ∈ Finset.range k, (1 + (c : ℝ) / (3 * (u (N + j) : ℝ))) ≤
      Real.exp (((c : ℝ) / 3) * C_σ) := by
  have h1 : ∀ j : ℕ, 1 + (c : ℝ) / (3 * (u (N + j) : ℝ)) ≤
      Real.exp ((c : ℝ) / (3 * (u (N + j) : ℝ))) := fun j => by
    linarith [Real.add_one_le_exp ((c : ℝ) / (3 * (u (N + j) : ℝ)))]
  have hprod : ∏ j ∈ Finset.range k, (1 + (c : ℝ) / (3 * (u (N + j) : ℝ))) ≤
      Real.exp (∑ j ∈ Finset.range k, (c : ℝ) / (3 * (u (N + j) : ℝ))) := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
        have hu_p : (0 : ℝ) < (u (N + k) : ℝ) := by exact_mod_cast (hodd (N + k)).1
        exact mul_le_mul ih (h1 k) (by positivity) (by positivity)
  refine hprod.trans (Real.exp_le_exp.mpr ?_)
  have hpow_le : ∀ j : ℕ, (1 : ℝ) / (u (N + j) : ℝ) ≤ (1 : ℝ) / (u (N + j) : ℝ) ^ σ := fun j => by
    have hge1 : (1 : ℝ) ≤ (u (N + j) : ℝ) := by exact_mod_cast (hodd (N + j)).1
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) _)
      (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hge1 hσ1)
  have hsub : (Finset.range k).image (fun j => N + j) ⊆ Finset.range (N + k) := fun m hm => by
    rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
  have hsum_le : ∑ j ∈ Finset.range k, (1 : ℝ) / (u (N + j) : ℝ) ^ σ ≤ C_σ := by
    calc ∑ j ∈ Finset.range k, (1 : ℝ) / (u (N + j) : ℝ) ^ σ
        = ∑ m ∈ (Finset.range k).image (fun j => N + j), (1 : ℝ) / (u m : ℝ) ^ σ :=
            (Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / (u m : ℝ) ^ σ) fun _ _ _ _ heq => by omega).symm
      _ ≤ ∑ m ∈ Finset.range (N + k), (1 : ℝ) / (u m : ℝ) ^ σ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ C_σ := hser (N + k)
  have hc_nn : (0 : ℝ) ≤ (c : ℝ) / 3 := by positivity
  calc ∑ j ∈ Finset.range k, (c : ℝ) / (3 * (u (N + j) : ℝ))
      = ((c : ℝ) / 3) * ∑ j ∈ Finset.range k, (1 : ℝ) / (u (N + j) : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ((c : ℝ) / 3) * ∑ j ∈ Finset.range k, (1 : ℝ) / (u (N + j) : ℝ) ^ σ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hpow_le j) hc_nn
    _ ≤ ((c : ℝ) / 3) * C_σ := mul_le_mul_of_nonneg_left hsum_le hc_nn

/-- **Quantitative Odd-`c` Suffix-Minimum Harmonic Tail & Mahler Relative-Excess Decay.** -/
theorem unconditional_odd_c_suffix_min_power_tail_and_mahler_excess
    {c : ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) {σ : ℝ}
    (hσ_lo : binaryEntropyC (Real.log 2 / Real.log 3) < σ) (hσ_hi : σ < 1) :
    ∃ C_σ : ℝ, 0 < C_σ ∧
      ∀ {u : ℕ → ℕ}, (∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) → Function.Injective u →
        ∀ (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c),
        Summable (fun t : ℕ => (1 : ℝ) / (u t : ℝ) ^ σ) ∧
        (∀ N : ℕ, (∀ M : ℕ, N ≤ M → u N ≤ u M) →
          Summable (fun k : ℕ => (1 : ℝ) / (u (N + k) : ℝ)) ∧
          ∑' k : ℕ, (1 : ℝ) / (u (N + k) : ℝ) ≤
            (∑' k : ℕ, (1 : ℝ) / (u (N + k) : ℝ) ^ σ) * (u N : ℝ) ^ (-(1 - σ)) ∧
          ∑' k : ℕ, (1 : ℝ) / (u (N + k) : ℝ) ≤ C_σ * (u N : ℝ) ^ (-(1 - σ)) ∧
          (oddCSyrRem c hstep N - (c : ℝ)) / ((u N : ℝ) + (c : ℝ)) <
            oddCSyrRem c hstep N / (u N : ℝ) ∧
          oddCSyrRem c hstep N / (u N : ℝ) ≤
            ((c : ℝ) / 3) * Real.exp (((c : ℝ) / 3) * C_σ) *
              (∑' k : ℕ, (1 : ℝ) / (u (N + k) : ℝ) ^ σ) * (u N : ℝ) ^ (-(1 - σ))) ∧
        (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (∀ M : ℕ, N ≤ M → u N ≤ u M) →
          oddCSyrRem c hstep N / (u N : ℝ) ≤ ε * (u N : ℝ) ^ (-(1 - σ))) := by
  obtain ⟨C_σ, hCσ_pos, _, hsyr⟩ := unconditional_odd_c_nonperiodic_rpow_summable hc_odd hσ_lo
  have hσ_pos : 0 < σ := by
    have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hl3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    linarith [binaryEntropyC_pos_of_mem (div_pos hl2 hl3)
      ((div_lt_one hl3).mpr (Real.log_lt_log (by norm_num) (by norm_num)))]
  refine ⟨C_σ, hCσ_pos, ?_⟩
  intro u hodd hinj hstep
  obtain ⟨hsum_σ, hbd_σ⟩ := hsyr hodd hinj hstep
  obtain ⟨hR_gt, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    odd_c_unconditional_archimedean_3R_minus_c_cascade hc_odd hc3 hodd hinj hstep
  obtain ⟨_, _, _, _, hsum_ratio, _⟩ :=
    odd_c_unconditional_carry_lock_and_log_moment_mahler_series hc_odd hc3 hodd hinj hstep
  have hsum1 : Summable (fun t : ℕ => (1 : ℝ) / (u t : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun t => by
      have hge1 : (1 : ℝ) ≤ (u t : ℝ) := by exact_mod_cast (hodd t).1
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) _)
        (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hge1 hσ_hi.le)) hsum_σ
  have htsum_σ_le : ∀ N : ℕ, ∑' k : ℕ, (1 : ℝ) / (u (N + k) : ℝ) ^ σ ≤ C_σ := fun N => by
    have hsh : Summable (fun k : ℕ => (1 : ℝ) / (u (N + k) : ℝ) ^ σ) :=
      hsum_σ.comp_injective fun _ _ h => by omega
    refine hsh.tsum_le_of_sum_range_le fun M => ?_
    have hsub : (Finset.range M).image (fun k => N + k) ⊆ Finset.range (N + M) := fun m hm => by
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
    calc ∑ k ∈ Finset.range M, (1 : ℝ) / (u (N + k) : ℝ) ^ σ
        = ∑ m ∈ (Finset.range M).image (fun k => N + k), (1 : ℝ) / (u m : ℝ) ^ σ :=
            (Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / (u m : ℝ) ^ σ) fun _ _ _ _ heq => by omega).symm
      _ ≤ ∑ m ∈ Finset.range (N + M), (1 : ℝ) / (u m : ℝ) ^ σ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ C_σ := hbd_σ (N + M)
  have hmain : ∀ N : ℕ, (∀ M : ℕ, N ≤ M → u N ≤ u M) →
      Summable (fun k : ℕ => (1 : ℝ) / (u (N + k) : ℝ)) ∧
      ∑' k : ℕ, (1 : ℝ) / (u (N + k) : ℝ) ≤
        (∑' k : ℕ, (1 : ℝ) / (u (N + k) : ℝ) ^ σ) * (u N : ℝ) ^ (-(1 - σ)) ∧
      ∑' k : ℕ, (1 : ℝ) / (u (N + k) : ℝ) ≤ C_σ * (u N : ℝ) ^ (-(1 - σ)) ∧
      (oddCSyrRem c hstep N - (c : ℝ)) / ((u N : ℝ) + (c : ℝ)) <
        oddCSyrRem c hstep N / (u N : ℝ) ∧
      oddCSyrRem c hstep N / (u N : ℝ) ≤
        ((c : ℝ) / 3) * Real.exp (((c : ℝ) / 3) * C_σ) *
          (∑' k : ℕ, (1 : ℝ) / (u (N + k) : ℝ) ^ σ) * (u N : ℝ) ^ (-(1 - σ)) := by
    intro N hmin
    have huN_pos : (0 : ℝ) < (u N : ℝ) := by exact_mod_cast (hodd N).1
    have hsh1 : Summable (fun k : ℕ => (1 : ℝ) / (u (N + k) : ℝ)) :=
      hsum1.comp_injective fun _ _ h => by omega
    have hshσ : Summable (fun k : ℕ => (1 : ℝ) / (u (N + k) : ℝ) ^ σ) :=
      hsum_σ.comp_injective fun _ _ h => by omega
    have hterm : ∀ k : ℕ, (1 : ℝ) / (u (N + k) : ℝ) ≤
        (1 : ℝ) / (u (N + k) : ℝ) ^ σ * (u N : ℝ) ^ (-(1 - σ)) := fun k => by
      have huk_pos : (0 : ℝ) < (u (N + k) : ℝ) := by exact_mod_cast (hodd (N + k)).1
      have huk_ge : (u N : ℝ) ≤ (u (N + k) : ℝ) := by exact_mod_cast hmin (N + k) (by omega)
      have hpow_ge : (u N : ℝ) ^ (1 - σ) ≤ (u (N + k) : ℝ) ^ (1 - σ) :=
        Real.rpow_le_rpow huN_pos.le huk_ge (by linarith)
      have hsplit : (u (N + k) : ℝ) = (u (N + k) : ℝ) ^ σ * (u (N + k) : ℝ) ^ (1 - σ) := by
        rw [← Real.rpow_add huk_pos]; norm_num
      rw [Real.rpow_neg huN_pos.le, ← div_eq_mul_inv, div_div]
      exact one_div_le_one_div_of_le (by positivity)
        (by conv_rhs => rw [hsplit]
            exact mul_le_mul_of_nonneg_left hpow_ge (Real.rpow_nonneg huk_pos.le σ))
    have htail_le : ∑' k : ℕ, (1 : ℝ) / (u (N + k) : ℝ) ≤
        (∑' k : ℕ, (1 : ℝ) / (u (N + k) : ℝ) ^ σ) * (u N : ℝ) ^ (-(1 - σ)) := by
      have hts := hsh1.tsum_le_tsum hterm (hshσ.mul_right _)
      rwa [tsum_mul_right] at hts
    have htail_C : ∑' k : ℕ, (1 : ℝ) / (u (N + k) : ℝ) ≤ C_σ * (u N : ℝ) ^ (-(1 - σ)) :=
      htail_le.trans (mul_le_mul_of_nonneg_right (htsum_σ_le N) (by positivity))
    have hRN_gt : (c : ℝ) < oddCSyrRem c hstep N := hR_gt N
    have hlt_frac : (oddCSyrRem c hstep N - (c : ℝ)) / ((u N : ℝ) + (c : ℝ)) <
        oddCSyrRem c hstep N / (u N : ℝ) := by
      have hc_p : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
      rw [div_lt_div_iff₀ (by positivity) huN_pos]
      nlinarith
    have hrat_term : ∀ k : ℕ,
        ((3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N) * oddCSyrRatioTerm hstep (N + k) / (u N : ℝ) ≤
          Real.exp (((c : ℝ) / 3) * C_σ) * ((1 : ℝ) / (u (N + k) : ℝ)) := fun k => by
      have huk_pos : (0 : ℝ) < (u (N + k) : ℝ) := by exact_mod_cast (hodd (N + k)).1
      have hsum_split : oddCSyrSum hstep (N + k) = oddCSyrSum hstep N + oddCSyrDeltaS hstep N k := by
        unfold oddCSyrSum oddCSyrDeltaS; exact Finset.sum_range_add _ N k
      have hcancel : ((3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N) * oddCSyrRatioTerm hstep (N + k) =
          (2 : ℝ) ^ oddCSyrDeltaS hstep N k / (3 : ℝ) ^ k := by
        unfold oddCSyrRatioTerm; rw [hsum_split, pow_add, pow_add]
        have h2N : (2 : ℝ) ^ oddCSyrSum hstep N ≠ 0 := by positivity
        have h3N : (3 : ℝ) ^ N ≠ 0 := by positivity
        field_simp [h2N, h3N]
      have hslice := oddCSyr_slice_exact_identity hodd hstep N k
      have hprod_le := carry_tail_prod_le_exp (c := c) hodd hσ_pos.le hbd_σ hσ_hi.le N k
      have hratio_eq : (2 : ℝ) ^ oddCSyrDeltaS hstep N k / (3 : ℝ) ^ k / (u N : ℝ) =
          (∏ j ∈ Finset.range k, (1 + (c : ℝ) / (3 * (u (N + j) : ℝ)))) / (u (N + k) : ℝ) := by
        have h2d : (2 : ℝ) ^ oddCSyrDeltaS hstep N k ≠ 0 := by positivity
        have h3k : (3 : ℝ) ^ k ≠ 0 := by positivity
        rw [hslice]; field_simp [huN_pos.ne', h2d, h3k]
      rw [hcancel, hratio_eq, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right hprod_le (by positivity)
    have hrem_bd : oddCSyrRem c hstep N / (u N : ℝ) ≤
        ((c : ℝ) / 3) * Real.exp (((c : ℝ) / 3) * C_σ) *
          (∑' k : ℕ, (1 : ℝ) / (u (N + k) : ℝ) ^ σ) * (u N : ℝ) ^ (-(1 - σ)) := by
      rw [odd_c_tail_formula_pub hstep hsum_ratio N]
      have hsh_rat : Summable (fun k : ℕ =>
          ((3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N) * oddCSyrRatioTerm hstep (N + k) / (u N : ℝ)) :=
        ((hsum_ratio.comp_injective fun _ _ h => by omega).mul_left _).div_const _
      have hts := hsh_rat.tsum_le_tsum hrat_term (hsh1.mul_left _)
      rw [tsum_mul_left] at hts
      have hrew : ((c : ℝ) / 3) * ((3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N) *
            (∑' k : ℕ, oddCSyrRatioTerm hstep (N + k)) / (u N : ℝ) =
          ((c : ℝ) / 3) * ∑' k : ℕ,
            ((3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N) * oddCSyrRatioTerm hstep (N + k) / (u N : ℝ) := by
        rw [show (∑' k : ℕ, ((3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N) *
              oddCSyrRatioTerm hstep (N + k) / (u N : ℝ)) =
            ((3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N) *
              (∑' k : ℕ, oddCSyrRatioTerm hstep (N + k)) / (u N : ℝ) by
          rw [tsum_div_const, tsum_mul_left]]
        ring
      rw [hrew]
      have h1 := mul_le_mul_of_nonneg_left hts (by positivity : (0 : ℝ) ≤ (c : ℝ) / 3)
      have h2 := mul_le_mul_of_nonneg_left htail_le
        (by positivity : (0 : ℝ) ≤ ((c : ℝ) / 3) * Real.exp (((c : ℝ) / 3) * C_σ))
      linarith
    exact ⟨hsh1, htail_le, htail_C, hlt_frac, hrem_bd⟩
  refine ⟨hsum_σ, hmain, ?_⟩
  intro ε hε
  set K_exp : ℝ := ((c : ℝ) / 3) * Real.exp (((c : ℝ) / 3) * C_σ)
  have hK_pos : 0 < K_exp := by positivity
  have ht_zero : Tendsto (fun N : ℕ => ∑' k : ℕ, (1 : ℝ) / (u (N + k) : ℝ) ^ σ) atTop (nhds 0) := by
    have hsplit : ∀ N : ℕ, ∑' k : ℕ, (1 : ℝ) / (u (N + k) : ℝ) ^ σ =
        (∑' t : ℕ, (1 : ℝ) / (u t : ℝ) ^ σ) - ∑ t ∈ Finset.range N, (1 : ℝ) / (u t : ℝ) ^ σ :=
      fun N => by linarith [tail_tsum_split_c hsum_σ N]
    have hconv : Tendsto (fun N : ℕ =>
        (∑' t : ℕ, (1 : ℝ) / (u t : ℝ) ^ σ) - ∑ t ∈ Finset.range N, (1 : ℝ) / (u t : ℝ) ^ σ)
        atTop (nhds ((∑' t : ℕ, (1 : ℝ) / (u t : ℝ) ^ σ) - ∑' t : ℕ, (1 : ℝ) / (u t : ℝ) ^ σ)) :=
      tendsto_const_nhds.sub hsum_σ.hasSum.tendsto_sum_nat
    rw [sub_self] at hconv
    exact hconv.congr fun N => (hsplit N).symm
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp ht_zero) (ε / K_exp) (div_pos hε hK_pos)
  refine ⟨N₀, fun N hN hmin => ?_⟩
  have htail_lt : ∑' k : ℕ, (1 : ℝ) / (u (N + k) : ℝ) ^ σ ≤ ε / K_exp := by
    have hd := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => by positivity)] at hd
    exact hd.le
  have hrem := (hmain N hmin).2.2.2.2
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left htail_lt hK_pos.le)
    (by positivity : (0 : ℝ) ≤ (u N : ℝ) ^ (-(1 - σ)))
  rw [mul_div_cancel₀ _ hK_pos.ne'] at hm
  exact hrem.trans hm

/-! ## 3. Zero-Diophantine Logarithmic Ballot-Cone Horizon -/

/-- **Zero-Diophantine Logarithmic Ballot-Cone Horizon:**
Using only `∑_{j < K} 1 / u(N + j) ≤ C_σ * u(N)^{-(1-σ)}`, whenever `1 ≤ K` and
`3 ^ K < (3 / (2 * c * C_σ)) * (u N)^(1 - σ)`, every suffix minimum obeys `2 ^ ΔS_K < 3 ^ K`. -/
theorem unconditional_odd_c_zero_diophantine_ballot_cone
    {c : ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) {σ : ℝ}
    (hσ_lo : binaryEntropyC (Real.log 2 / Real.log 3) < σ) (hσ_hi : σ < 1) :
    ∃ C_σ : ℝ, 0 < C_σ ∧
      ∀ {u : ℕ → ℕ}, (∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) → Function.Injective u →
        ∀ (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c),
        ∀ {N K : ℕ}, 1 ≤ K → (∀ M : ℕ, N ≤ M → u N ≤ u M) →
          (3 : ℝ) ^ K < (3 / (2 * (c : ℝ) * C_σ)) * (u N : ℝ) ^ (1 - σ) →
          2 ^ oddCSyrDeltaS hstep N K < 3 ^ K := by
  obtain ⟨C_σ, hCσ_pos, _, hsyr⟩ := unconditional_odd_c_nonperiodic_rpow_summable hc_odd hσ_lo
  refine ⟨C_σ, hCσ_pos, ?_⟩
  intro u hodd hinj hstep N K hK hmin hbig
  by_contra hge; push Not at hge
  obtain ⟨hsum_σ, hbd_σ⟩ := hsyr hodd hinj hstep
  have huN_pos : (0 : ℝ) < (u N : ℝ) := by exact_mod_cast (hodd N).1
  have huNK_pos : (0 : ℝ) < (u (N + K) : ℝ) := by exact_mod_cast (hodd (N + K)).1
  have hlog_nn : 0 ≤ Real.log ((u (N + K) : ℝ) / (u N : ℝ)) :=
    Real.log_nonneg ((one_le_div huN_pos).mpr (by exact_mod_cast hmin (N + K) (by omega)))
  have hid := oddCSyr_slice_exact_identity hodd hstep N K
  have hprod_pos : ∀ j ∈ Finset.range K, 0 < 1 + (c : ℝ) / (3 * (u (N + j) : ℝ)) := fun j _ => by
    have : (0 : ℝ) < (u (N + j) : ℝ) := by exact_mod_cast (hodd (N + j)).1
    positivity
  have hlog_eq : Real.log ((u (N + K) : ℝ) / (u N : ℝ)) =
      (K : ℝ) * Real.log 3 - (oddCSyrDeltaS hstep N K : ℝ) * Real.log 2 +
        ∑ j ∈ Finset.range K, Real.log (1 + (c : ℝ) / (3 * (u (N + j) : ℝ))) := by
    have hrat : (u (N + K) : ℝ) / (u N : ℝ) =
        ((3 : ℝ) ^ K / (2 : ℝ) ^ oddCSyrDeltaS hstep N K) *
          ∏ j ∈ Finset.range K, (1 + (c : ℝ) / (3 * (u (N + j) : ℝ))) := by
      rw [hid]; field_simp [huN_pos.ne']
    rw [hrat, Real.log_mul (by positivity) (Finset.prod_pos hprod_pos).ne',
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_prod (fun j hj => (hprod_pos j hj).ne')]
  have hsum_ub : ∑ j ∈ Finset.range K, Real.log (1 + (c : ℝ) / (3 * (u (N + j) : ℝ))) ≤
      ((c : ℝ) / 3) * C_σ * (u N : ℝ) ^ (-(1 - σ)) := by
    have hsub : (Finset.range K).image (fun j => N + j) ⊆ Finset.range (N + K) := fun m hm => by
      rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
    have hσ_bd : ∑ j ∈ Finset.range K, (1 : ℝ) / (u (N + j) : ℝ) ^ σ ≤ C_σ := by
      calc ∑ j ∈ Finset.range K, (1 : ℝ) / (u (N + j) : ℝ) ^ σ
          = ∑ m ∈ (Finset.range K).image (fun j => N + j), (1 : ℝ) / (u m : ℝ) ^ σ :=
              (Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / (u m : ℝ) ^ σ) fun _ _ _ _ heq => by omega).symm
        _ ≤ ∑ m ∈ Finset.range (N + K), (1 : ℝ) / (u m : ℝ) ^ σ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ C_σ := hbd_σ (N + K)
    calc ∑ j ∈ Finset.range K, Real.log (1 + (c : ℝ) / (3 * (u (N + j) : ℝ)))
        ≤ ∑ j ∈ Finset.range K, (c : ℝ) / (3 * (u (N + j) : ℝ)) :=
            Finset.sum_le_sum fun j hj => by linarith [Real.log_le_sub_one_of_pos (hprod_pos j hj)]
      _ = ((c : ℝ) / 3) * ∑ j ∈ Finset.range K, (1 : ℝ) / (u (N + j) : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ((c : ℝ) / 3) * ∑ j ∈ Finset.range K,
            (1 : ℝ) / (u (N + j) : ℝ) ^ σ * (u N : ℝ) ^ (-(1 - σ)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
            have huj_pos : (0 : ℝ) < (u (N + j) : ℝ) := by exact_mod_cast (hodd (N + j)).1
            have hpow_ge : (u N : ℝ) ^ (1 - σ) ≤ (u (N + j) : ℝ) ^ (1 - σ) :=
              Real.rpow_le_rpow huN_pos.le (by exact_mod_cast hmin (N + j) (by omega)) (by linarith)
            have hsp : (u (N + j) : ℝ) = (u (N + j) : ℝ) ^ σ * (u (N + j) : ℝ) ^ (1 - σ) := by
              rw [← Real.rpow_add huj_pos]; norm_num
            rw [Real.rpow_neg huN_pos.le, ← div_eq_mul_inv, div_div]
            exact one_div_le_one_div_of_le (by positivity)
              (by conv_rhs => rw [hsp]
                  exact mul_le_mul_of_nonneg_left hpow_ge (Real.rpow_nonneg huj_pos.le σ))
      _ = ((c : ℝ) / 3) * (∑ j ∈ Finset.range K, (1 : ℝ) / (u (N + j) : ℝ) ^ σ) *
            (u N : ℝ) ^ (-(1 - σ)) := by rw [← Finset.sum_mul, mul_assoc]
      _ ≤ ((c : ℝ) / 3) * C_σ * (u N : ℝ) ^ (-(1 - σ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ_bd (by positivity)) (by positivity)
  have hne : 2 ^ oddCSyrDeltaS hstep N K ≠ 3 ^ K := fun heq => by
    have h2 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide)
      (by rw [heq]; exact dvd_pow_self 3 (by omega : K ≠ 0))
    omega
  have hstrict : 3 ^ K + 1 ≤ 2 ^ oddCSyrDeltaS hstep N K := by omega
  have hgap_lb : (1 : ℝ) / (2 * (3 : ℝ) ^ K) ≤
      (oddCSyrDeltaS hstep N K : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
    have hratio : 1 + 1 / (3 : ℝ) ^ K ≤ (2 : ℝ) ^ oddCSyrDeltaS hstep N K / (3 : ℝ) ^ K := by
      rw [show 1 + 1 / (3 : ℝ) ^ K = ((3 : ℝ) ^ K + 1) / (3 : ℝ) ^ K by field_simp]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hstrict) (by positivity)
    have hl := Real.log_le_log (by positivity : (0 : ℝ) < 1 + 1 / (3 : ℝ) ^ K) hratio
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
    have hx_le1 : 1 / (3 : ℝ) ^ K ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have h1 := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (3 : ℝ) ^ K)
    have h2 : (1 : ℝ) / (2 * (3 : ℝ) ^ K) ≤ 1 - (1 + 1 / (3 : ℝ) ^ K)⁻¹ := by
      have hrw : 1 - (1 + 1 / (3 : ℝ) ^ K)⁻¹ = (1 / (3 : ℝ) ^ K) / (1 + 1 / (3 : ℝ) ^ K) := by
        field_simp; ring
      rw [hrw, div_le_div_iff₀ (by positivity) (by positivity)]
      have h3p : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
      have hmul : (1 / (3 : ℝ) ^ K) * (2 * (3 : ℝ) ^ K) = 2 := by field_simp [h3p.ne']
      linarith
    linarith
  have hup_lt : ((c : ℝ) / 3) * C_σ * (u N : ℝ) ^ (-(1 - σ)) < 1 / (2 * (3 : ℝ) ^ K) := by
    have hc_p : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
    have h3K_p : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
    have hup_p : (0 : ℝ) < (u N : ℝ) ^ (1 - σ) := by positivity
    have hmul : (3 : ℝ) ^ K * (2 * (c : ℝ) * C_σ) < 3 * (u N : ℝ) ^ (1 - σ) := by
      have h1 := mul_lt_mul_of_pos_right hbig (by positivity : (0 : ℝ) < 2 * (c : ℝ) * C_σ)
      have hr : (3 / (2 * (c : ℝ) * C_σ)) * (u N : ℝ) ^ (1 - σ) * (2 * (c : ℝ) * C_σ) =
          3 * (u N : ℝ) ^ (1 - σ) := by field_simp [hc_p.ne', hCσ_pos.ne']
      linarith
    rw [Real.rpow_neg huN_pos.le, ← div_eq_mul_inv, div_lt_div_iff₀ hup_p (by positivity)]
    linarith
  linarith

/-! ## 4. Odd-`c` Periodic Cycle `σ`-Sum, `Seam2A` `S^{20/19}` Floor, & `3x + 5` Witnesses -/

/-- Minimal periodic shortcut cycle witness for `collatzShortcutC c`. -/
structure OddCShortcutCycle (c : ℕ) where
  x_min : ℕ
  period : ℕ
  hx_pos : 1 ≤ x_min
  hS_pos : 1 ≤ period
  hret : (collatzShortcutC c)^[period] x_min = x_min
  hmin : ∀ t : ℕ, x_min ≤ (collatzShortcutC c)^[t] x_min
  hprim : ∀ t₁ t₂ : ℕ, t₁ < period → t₂ < period →
    (collatzShortcutC c)^[t₁] x_min = (collatzShortcutC c)^[t₂] x_min → t₁ = t₂

theorem odd_c_cycle_rpow_sum_and_seam2a_floor {c : ℕ} (hc_odd : c % 2 = 1) {σ : ℝ}
    (hσ_lo : binaryEntropyC (Real.log 2 / Real.log 3) < σ) (hσ_hi : σ ≤ 1) :
    ∃ C_σ : ℝ, 0 < C_σ ∧
      ∀ W : OddCShortcutCycle c,
        (∑ t ∈ Finset.range W.period, (1 : ℝ) / ((collatzShortcutC c)^[t] W.x_min : ℝ) ^ σ ≤ C_σ) ∧
        ((W.period : ℝ) * Real.log 2 - (onesCountC c W.period W.x_min : ℝ) * Real.log 3 ≤
          ((c : ℝ) * C_σ / 3) * (W.x_min : ℝ) ^ (-(1 - σ))) ∧
        ((((Finset.range W.period).filter (fun t =>
          35 * (W.x_min : ℝ) < ((collatzShortcutC c)^[t] W.x_min : ℝ))).card : ℝ) <
            (1 / 4 : ℝ) * (W.period : ℝ) →
          ((3 : ℝ) / (4 * C_σ)) ^ (1 / σ) / 35 * (W.period : ℝ) ^ (1 / σ) ≤ (W.x_min : ℝ)) := by
  obtain ⟨C_σ, hCσ_pos, hfin⟩ := forward_invariant_inj_finset_rpow_sum_le_odd_c hc_odd hσ_lo
  have hσ_pos : 0 < σ := by
    have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hl3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    linarith [binaryEntropyC_pos_of_mem (div_pos hl2 hl3)
      ((div_lt_one hl3).mpr (Real.log_lt_log (by norm_num) (by norm_num)))]
  refine ⟨C_σ, hCσ_pos, fun W => ?_⟩
  have hper_mod : ∀ n : ℕ, (collatzShortcutC c)^[n] W.x_min =
      (collatzShortcutC c)^[n % W.period] W.x_min := fun n => by
    have hq : ∀ q r : ℕ, (collatzShortcutC c)^[q * W.period + r] W.x_min =
        (collatzShortcutC c)^[r] W.x_min := fun q r => by
      induction q with
      | zero => simp
      | succ q ih =>
          rw [show (q + 1) * W.period + r = q * W.period + r + W.period by ring,
            Function.iterate_add_apply, W.hret, ih]
    conv_lhs => rw [show n = (n / W.period) * W.period + n % W.period by
      have := Nat.div_add_mod n W.period; linarith [Nat.mul_comm W.period (n / W.period)]]
    exact hq (n / W.period) (n % W.period)
  let S_orb : Finset ℕ := (Finset.range W.period).image (fun t => (collatzShortcutC c)^[t] W.x_min)
  let A : Set ℕ := S_orb
  have hinv : ∀ x ∈ A, collatzShortcutC c x ∈ A := by
    rintro x hx; rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨t, _, rfl⟩
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(t + 1) % W.period,
      Finset.mem_range.mpr (Nat.mod_lt _ W.hS_pos), ?_⟩)
    rw [← hper_mod (t + 1), Function.iterate_succ_apply']
  have hinj : Set.InjOn (collatzShortcutC c) A := by
    rintro x hx y hy heq
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨t₁, ht1, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨t₂, ht2, rfl⟩
    have ht1' := Finset.mem_range.mp ht1; have ht2' := Finset.mem_range.mp ht2
    have h1 : (collatzShortcutC c)^[(t₁ + 1) % W.period] W.x_min =
        (collatzShortcutC c)^[(t₂ + 1) % W.period] W.x_min := by
      rw [← hper_mod, ← hper_mod, Function.iterate_succ_apply', Function.iterate_succ_apply', heq]
    have hm_eq := W.hprim _ _ (Nat.mod_lt _ W.hS_pos) (Nat.mod_lt _ W.hS_pos) h1
    have ht_eq : t₁ = t₂ := by
      by_cases h1l : t₁ + 1 < W.period <;> by_cases h2l : t₂ + 1 < W.period
      · rw [Nat.mod_eq_of_lt h1l, Nat.mod_eq_of_lt h2l] at hm_eq; omega
      · have : t₂ + 1 = W.period := by omega
        rw [Nat.mod_eq_of_lt h1l, this, Nat.mod_self] at hm_eq; omega
      · have : t₁ + 1 = W.period := by omega
        rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2l] at hm_eq; omega
      · omega
    subst ht_eq; rfl
  have hsum_le : ∑ t ∈ Finset.range W.period, (1 : ℝ) / ((collatzShortcutC c)^[t] W.x_min : ℝ) ^ σ ≤ C_σ := by
    have heq : ∑ t ∈ Finset.range W.period, (1 : ℝ) / ((collatzShortcutC c)^[t] W.x_min : ℝ) ^ σ =
        ∑ x ∈ S_orb, (1 : ℝ) / (x : ℝ) ^ σ :=
      (Finset.sum_image (f := fun x : ℕ => (1 : ℝ) / (x : ℝ) ^ σ) fun a ha b hb h =>
        W.hprim a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h).symm
    rw [heq]
    refine hfin A (fun x hx => ?_) hinv hinj S_orb (fun _ hx => hx)
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨t, _, rfl⟩
    exact collatzShortcutC_iterate_pos c t W.hx_pos
  have hlog_gap : (W.period : ℝ) * Real.log 2 - (onesCountC c W.period W.x_min : ℝ) * Real.log 3 ≤
      ((c : ℝ) * C_σ / 3) * (W.x_min : ℝ) ^ (-(1 - σ)) := by
    have hstep_log : ∀ t : ℕ, Real.log ((collatzShortcutC c)^[t + 1] W.x_min : ℝ) -
        Real.log ((collatzShortcutC c)^[t] W.x_min : ℝ) ≤
        (if (collatzShortcutC c)^[t] W.x_min % 2 = 1 then
          Real.log 3 + (c : ℝ) / (3 * ((collatzShortcutC c)^[t] W.x_min : ℝ)) else 0) - Real.log 2 := by
      intro t
      set y := (collatzShortcutC c)^[t] W.x_min
      have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast collatzShortcutC_iterate_pos c t W.hx_pos
      rw [Function.iterate_succ_apply']
      change Real.log (collatzShortcutC c y : ℝ) - Real.log (y : ℝ) ≤
        (if y % 2 = 1 then Real.log 3 + (c : ℝ) / (3 * (y : ℝ)) else 0) - Real.log 2
      by_cases hev : y % 2 = 0
      · have hne1 : ¬(y % 2 = 1) := by omega
        have hsc : (collatzShortcutC c y : ℝ) = (y : ℝ) / 2 := by
          unfold collatzShortcutC; simp only [hev, ↓reduceIte]
          have h : ((y / 2 : ℕ) : ℝ) * 2 = (y : ℝ) := by exact_mod_cast (by omega : y / 2 * 2 = y)
          linarith
        simp only [hne1, ↓reduceIte, zero_sub]
        rw [hsc, Real.log_div hy_pos.ne' (by norm_num)]
        linarith
      · have hodd : y % 2 = 1 := by omega
        have hsc : (collatzShortcutC c y : ℝ) = (3 / 2 : ℝ) * (y : ℝ) * (1 + (c : ℝ) / (3 * (y : ℝ))) := by
          unfold collatzShortcutC; simp only [hev, ↓reduceIte]
          have h : (((3 * y + c) / 2 : ℕ) : ℝ) * 2 = 3 * (y : ℝ) + (c : ℝ) := by
            exact_mod_cast (by omega : (3 * y + c) / 2 * 2 = 3 * y + c)
          field_simp [hy_pos.ne']; linarith
        simp only [hodd, ↓reduceIte]
        have h1p : (0 : ℝ) < 1 + (c : ℝ) / (3 * (y : ℝ)) := by positivity
        rw [hsc, Real.log_mul (by positivity) h1p.ne', Real.log_mul (by norm_num) hy_pos.ne',
          Real.log_div (by norm_num) (by norm_num)]
        linarith [Real.log_le_sub_one_of_pos h1p]
    have htel : ∑ t ∈ Finset.range W.period,
        (Real.log ((collatzShortcutC c)^[t + 1] W.x_min : ℝ) -
          Real.log ((collatzShortcutC c)^[t] W.x_min : ℝ)) = 0 := by
      rw [Finset.sum_range_sub (fun t => Real.log ((collatzShortcutC c)^[t] W.x_min : ℝ)),
        W.hret, Function.iterate_zero_apply, sub_self]
    have hsum_step := Finset.sum_le_sum fun t (_ : t ∈ Finset.range W.period) => hstep_log t
    rw [htel] at hsum_step
    have hcard_ones : ∑ t ∈ Finset.range W.period,
        (if (collatzShortcutC c)^[t] W.x_min % 2 = 1 then Real.log 3 else 0) =
        (onesCountC c W.period W.x_min : ℝ) * Real.log 3 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1; exact_mod_cast (by
        unfold onesCountC parityVecC
        refine Finset.card_bij (fun t ht => ⟨t, Finset.mem_range.mp (Finset.mem_filter.mp ht).1⟩)
          (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp [(Finset.mem_filter.mp ht).2]⟩)
          (fun _ _ _ _ h => congrArg Fin.val h)
          (fun i hi => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, by
            have := (Finset.mem_filter.mp hi).2; simpa using this⟩, rfl⟩))
    have hcarry_le : ∑ t ∈ Finset.range W.period,
        (if (collatzShortcutC c)^[t] W.x_min % 2 = 1 then
          (c : ℝ) / (3 * ((collatzShortcutC c)^[t] W.x_min : ℝ)) else 0) ≤
        ((c : ℝ) * C_σ / 3) * (W.x_min : ℝ) ^ (-(1 - σ)) := by
      have hx_pos : (0 : ℝ) < (W.x_min : ℝ) := by exact_mod_cast W.hx_pos
      calc _ ≤ ∑ t ∈ Finset.range W.period, (c : ℝ) / (3 * ((collatzShortcutC c)^[t] W.x_min : ℝ)) :=
              Finset.sum_le_sum fun t _ => by split_ifs <;> [exact le_rfl; exact div_nonneg (Nat.cast_nonneg _) (by positivity)]
        _ = ((c : ℝ) / 3) * ∑ t ∈ Finset.range W.period, (1 : ℝ) / ((collatzShortcutC c)^[t] W.x_min : ℝ) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
        _ ≤ ((c : ℝ) / 3) * ∑ t ∈ Finset.range W.period,
              (1 : ℝ) / ((collatzShortcutC c)^[t] W.x_min : ℝ) ^ σ * (W.x_min : ℝ) ^ (-(1 - σ)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by positivity)
              have ht_pos : (0 : ℝ) < ((collatzShortcutC c)^[t] W.x_min : ℝ) := by
                exact_mod_cast collatzShortcutC_iterate_pos c t W.hx_pos
              have hp_ge : (W.x_min : ℝ) ^ (1 - σ) ≤ ((collatzShortcutC c)^[t] W.x_min : ℝ) ^ (1 - σ) :=
                Real.rpow_le_rpow hx_pos.le (by exact_mod_cast W.hmin t) (by linarith)
              have hsp : ((collatzShortcutC c)^[t] W.x_min : ℝ) =
                  ((collatzShortcutC c)^[t] W.x_min : ℝ) ^ σ *
                    ((collatzShortcutC c)^[t] W.x_min : ℝ) ^ (1 - σ) := by
                rw [← Real.rpow_add ht_pos]; norm_num
              rw [Real.rpow_neg hx_pos.le, ← div_eq_mul_inv, div_div]
              exact one_div_le_one_div_of_le (by positivity)
                (by conv_rhs => rw [hsp]
                    exact mul_le_mul_of_nonneg_left hp_ge (Real.rpow_nonneg ht_pos.le σ))
        _ = ((c : ℝ) / 3) * (∑ t ∈ Finset.range W.period,
              (1 : ℝ) / ((collatzShortcutC c)^[t] W.x_min : ℝ) ^ σ) * (W.x_min : ℝ) ^ (-(1 - σ)) := by
              rw [← Finset.sum_mul, mul_assoc]
        _ ≤ ((c : ℝ) * C_σ / 3) * (W.x_min : ℝ) ^ (-(1 - σ)) := by
              have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (c : ℝ) / 3))
                (by positivity : (0 : ℝ) ≤ (W.x_min : ℝ) ^ (-(1 - σ)))
              linarith
    have hsplit_rhs : ∑ t ∈ Finset.range W.period,
        ((if (collatzShortcutC c)^[t] W.x_min % 2 = 1 then
            Real.log 3 + (c : ℝ) / (3 * ((collatzShortcutC c)^[t] W.x_min : ℝ)) else 0) - Real.log 2) =
        (onesCountC c W.period W.x_min : ℝ) * Real.log 3 +
          (∑ t ∈ Finset.range W.period,
            if (collatzShortcutC c)^[t] W.x_min % 2 = 1 then
              (c : ℝ) / (3 * ((collatzShortcutC c)^[t] W.x_min : ℝ)) else 0) -
          (W.period : ℝ) * Real.log 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← hcard_ones, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
    linarith [hsum_step, hsplit_rhs, hcarry_le]
  refine ⟨hsum_le, hlog_gap, fun hfew => ?_⟩
  let E_in := (Finset.range W.period).filter (fun t =>
    ((collatzShortcutC c)^[t] W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ))
  let E_out := (Finset.range W.period).filter (fun t =>
    35 * (W.x_min : ℝ) < ((collatzShortcutC c)^[t] W.x_min : ℝ))
  have hpart : E_out.card + E_in.card = W.period := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.range W.period)
      (p := fun t => 35 * (W.x_min : ℝ) < ((collatzShortcutC c)^[t] W.x_min : ℝ))
    simpa only [E_out, E_in, not_lt, Finset.card_range] using this
  have hEin_ge : (3 / 4 : ℝ) * (W.period : ℝ) ≤ (E_in.card : ℝ) := by
    have hR : (E_out.card : ℝ) + (E_in.card : ℝ) = (W.period : ℝ) := by exact_mod_cast hpart
    linarith
  have hx_pos : (0 : ℝ) < (W.x_min : ℝ) := by exact_mod_cast W.hx_pos
  have hEin_sum : (E_in.card : ℝ) / (35 * (W.x_min : ℝ)) ^ σ ≤ C_σ := by
    calc (E_in.card : ℝ) / (35 * (W.x_min : ℝ)) ^ σ
        = ∑ _t ∈ E_in, (1 : ℝ) / (35 * (W.x_min : ℝ)) ^ σ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ t ∈ E_in, (1 : ℝ) / ((collatzShortcutC c)^[t] W.x_min : ℝ) ^ σ :=
            Finset.sum_le_sum fun t ht =>
              one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by exact_mod_cast collatzShortcutC_iterate_pos c t W.hx_pos) _)
                (Real.rpow_le_rpow (Nat.cast_nonneg _)
                  (Finset.mem_filter.mp ht).2 hσ_pos.le)
      _ ≤ ∑ t ∈ Finset.range W.period, (1 : ℝ) / ((collatzShortcutC c)^[t] W.x_min : ℝ) ^ σ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ C_σ := hsum_le
  have h34_le : ((3 : ℝ) / (4 * C_σ)) * (W.period : ℝ) ≤ (35 * (W.x_min : ℝ)) ^ σ := by
    have h1 : (3 / 4 : ℝ) * (W.period : ℝ) / (35 * (W.x_min : ℝ)) ^ σ ≤ C_σ :=
      (div_le_div_of_nonneg_right hEin_ge (by positivity)).trans hEin_sum
    have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < (35 * (W.x_min : ℝ)) ^ σ)).mp h1
    rw [show (3 : ℝ) / (4 * C_σ) * (W.period : ℝ) = ((3 / 4 : ℝ) * (W.period : ℝ)) / C_σ by
      field_simp [hCσ_pos.ne']]
    exact (div_le_iff₀ hCσ_pos).mpr (by linarith)
  have hpow := Real.rpow_le_rpow (by positivity) h34_le (by positivity : (0 : ℝ) ≤ 1 / σ)
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 35 * (W.x_min : ℝ)),
    mul_one_div_cancel hσ_pos.ne', Real.rpow_one] at hpow
  linarith

/-- Explicit positive `3x + 5` periodic shortcut cycle witnesses (`x_min = 1, 19, 23`). -/
def cycle3x5_1 : OddCShortcutCycle 5 where
  x_min := 1
  period := 3
  hx_pos := by decide
  hS_pos := by decide
  hret := by decide
  hmin := fun t => collatzShortcutC_iterate_pos 5 t (by decide : 1 ≤ 1)
  hprim := fun t₁ t₂ h1 h2 heq => by
    have hcases : ∀ a b : Fin 3, (collatzShortcutC 5)^[a.1] 1 = (collatzShortcutC 5)^[b.1] 1 → a = b := by
      decide
    exact congrArg Fin.val (hcases ⟨t₁, h1⟩ ⟨t₂, h2⟩ heq)

def cycle3x5_19 : OddCShortcutCycle 5 where
  x_min := 19
  period := 5
  hx_pos := by decide
  hS_pos := by decide
  hret := by decide
  hmin := fun t => by
    have hq : ∀ q r : ℕ, (collatzShortcutC 5)^[q * 5 + r] 19 = (collatzShortcutC 5)^[r] 19 :=
      fun q r => by induction q with
        | zero => simp
        | succ q ih =>
            rw [show (q + 1) * 5 + r = q * 5 + r + 5 by ring, Function.iterate_add_apply,
              (by decide : (collatzShortcutC 5)^[5] 19 = 19), ih]
    have ht : (collatzShortcutC 5)^[t] 19 = (collatzShortcutC 5)^[t % 5] 19 := by
      conv_lhs => rw [show t = (t / 5) * 5 + t % 5 by omega]
      exact hq _ _
    have hfin : ∀ r : ℕ, r < 5 → 19 ≤ (collatzShortcutC 5)^[r] 19 := by decide
    rw [ht]; exact hfin (t % 5) (Nat.mod_lt t (by decide))
  hprim := fun t₁ t₂ h1 h2 heq => by
    have hcases : ∀ a b : Fin 5, (collatzShortcutC 5)^[a.1] 19 = (collatzShortcutC 5)^[b.1] 19 → a = b := by
      decide
    exact congrArg Fin.val (hcases ⟨t₁, h1⟩ ⟨t₂, h2⟩ heq)

def cycle3x5_23 : OddCShortcutCycle 5 where
  x_min := 23
  period := 5
  hx_pos := by decide
  hS_pos := by decide
  hret := by decide
  hmin := fun t => by
    have hq : ∀ q r : ℕ, (collatzShortcutC 5)^[q * 5 + r] 23 = (collatzShortcutC 5)^[r] 23 :=
      fun q r => by induction q with
        | zero => simp
        | succ q ih =>
            rw [show (q + 1) * 5 + r = q * 5 + r + 5 by ring, Function.iterate_add_apply,
              (by decide : (collatzShortcutC 5)^[5] 23 = 23), ih]
    have ht : (collatzShortcutC 5)^[t] 23 = (collatzShortcutC 5)^[t % 5] 23 := by
      conv_lhs => rw [show t = (t / 5) * 5 + t % 5 by omega]
      exact hq _ _
    have hfin : ∀ r : ℕ, r < 5 → 23 ≤ (collatzShortcutC 5)^[r] 23 := by decide
    rw [ht]; exact hfin (t % 5) (Nat.mod_lt t (by decide))
  hprim := fun t₁ t₂ h1 h2 heq => by
    have hcases : ∀ a b : Fin 5, (collatzShortcutC 5)^[a.1] 23 = (collatzShortcutC 5)^[b.1] 23 → a = b := by
      decide
    exact congrArg Fin.val (hcases ⟨t₁, h1⟩ ⟨t₂, h2⟩ heq)

/-! ## 5. Principal Declaration `#244` -/

/-- **Principal Declaration `#244` (`odd_c_sub_unit_summability_mahler_tail_and_cycle_floor_core`):**
Bundles unconditional (`0` axioms; `collatz_conjecture_closed = false`) odd-`c` sub-unit
`σ = 19 / 20` power summability, `o(u_N^{-1/20})` Mahler relative-excess decay, zero-Diophantine
logarithmic ballot-cone horizon, `S^{20/19}` bounded-excursion cycle floor, and explicit `3x + 5`
cycle witnesses (`1, 19, 23`). -/
theorem odd_c_sub_unit_summability_mahler_tail_and_cycle_floor_core
    {c : ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    (∃ C19 : ℝ, 0 < C19 ∧
      (∀ {x₀ : ℕ}, 1 ≤ x₀ → Function.Injective (fun n : ℕ => (collatzShortcutC c)^[n] x₀) →
        Summable (fun n : ℕ => (1 : ℝ) / ((collatzShortcutC c)^[n] x₀ : ℝ) ^ (19 / 20 : ℝ)) ∧
        ∀ N : ℕ, ∑ n ∈ Finset.range N,
          (1 : ℝ) / ((collatzShortcutC c)^[n] x₀ : ℝ) ^ (19 / 20 : ℝ) ≤ C19) ∧
      (∀ {u : ℕ → ℕ}, (∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) → Function.Injective u →
        (∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) →
        Summable (fun t : ℕ => (1 : ℝ) / (u t : ℝ) ^ (19 / 20 : ℝ)) ∧
        ∀ N : ℕ, ∑ t ∈ Finset.range N, (1 : ℝ) / (u t : ℝ) ^ (19 / 20 : ℝ) ≤ C19)) ∧
    (∃ C_m : ℝ, 0 < C_m ∧
      ∀ {u : ℕ → ℕ}, (∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) → Function.Injective u →
        ∀ (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c),
        (∀ N : ℕ, (∀ M : ℕ, N ≤ M → u N ≤ u M) →
          ∑' k : ℕ, (1 : ℝ) / (u (N + k) : ℝ) ≤ C_m * (u N : ℝ) ^ (-(1 / 20 : ℝ)) ∧
          oddCSyrRem c hstep N / (u N : ℝ) ≤
            ((c : ℝ) / 3) * Real.exp (((c : ℝ) / 3) * C_m) *
              (∑' k : ℕ, (1 : ℝ) / (u (N + k) : ℝ) ^ (19 / 20 : ℝ)) * (u N : ℝ) ^ (-(1 / 20 : ℝ))) ∧
        (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (∀ M : ℕ, N ≤ M → u N ≤ u M) →
          oddCSyrRem c hstep N / (u N : ℝ) ≤ ε * (u N : ℝ) ^ (-(1 / 20 : ℝ)))) ∧
    (∃ C_b : ℝ, 0 < C_b ∧
      ∀ {u : ℕ → ℕ}, (∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) → Function.Injective u →
        ∀ (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c),
        ∀ {N K : ℕ}, 1 ≤ K → (∀ M : ℕ, N ≤ M → u N ≤ u M) →
          (3 : ℝ) ^ K < (3 / (2 * (c : ℝ) * C_b)) * (u N : ℝ) ^ (1 / 20 : ℝ) →
          2 ^ oddCSyrDeltaS hstep N K < 3 ^ K) ∧
    (∃ C_cyc : ℝ, 0 < C_cyc ∧
      ∀ W : OddCShortcutCycle c,
        (∑ t ∈ Finset.range W.period, (1 : ℝ) / ((collatzShortcutC c)^[t] W.x_min : ℝ) ^ (19 / 20 : ℝ) ≤ C_cyc) ∧
        ((((Finset.range W.period).filter (fun t =>
          35 * (W.x_min : ℝ) < ((collatzShortcutC c)^[t] W.x_min : ℝ))).card : ℝ) <
            (1 / 4 : ℝ) * (W.period : ℝ) →
          ((3 : ℝ) / (4 * C_cyc)) ^ (20 / 19 : ℝ) / 35 * (W.period : ℝ) ^ (20 / 19 : ℝ) ≤ (W.x_min : ℝ))) ∧
    (cycle3x5_1.x_min = 1 ∧ cycle3x5_19.x_min = 19 ∧ cycle3x5_23.x_min = 23) := by
  have h19 := binaryEntropyC_log3_two_lt_nineteen_twentieths
  have h1 : (1 - (19 / 20 : ℝ)) = 1 / 20 := by norm_num
  have h2 : (1 / (19 / 20 : ℝ)) = 20 / 19 := by norm_num
  obtain ⟨C19, hC19, hsum_all⟩ := unconditional_odd_c_nonperiodic_rpow_summable hc_odd h19
  obtain ⟨C_m, hCm, hmah⟩ :=
    unconditional_odd_c_suffix_min_power_tail_and_mahler_excess hc_pos hc_odd hc3 h19 (by norm_num)
  obtain ⟨C_b, hCb, hbal⟩ :=
    unconditional_odd_c_zero_diophantine_ballot_cone hc_pos hc_odd h19 (by norm_num)
  obtain ⟨C_cyc, hCcyc, hcyc⟩ := odd_c_cycle_rpow_sum_and_seam2a_floor hc_odd h19 (by norm_num)
  refine ⟨⟨C19, hC19, hsum_all⟩,
    ⟨C_m, hCm, fun {u} hodd hinj hstep => by
      obtain ⟨_, hm, ho⟩ := hmah hodd hinj hstep
      exact ⟨fun N hmin => ⟨by simpa [h1] using (hm N hmin).2.2.1,
          by simpa [h1] using (hm N hmin).2.2.2.2⟩,
        fun ε hε => by simpa [h1] using ho ε hε⟩⟩,
    ⟨C_b, hCb, fun {u} hodd hinj hstep {N K} hK hmin hbig =>
      hbal hodd hinj hstep hK hmin (by simpa [h1] using hbig)⟩,
    ⟨C_cyc, hCcyc, fun W => by
      obtain ⟨hs, _, hf⟩ := hcyc W
      exact ⟨hs, by simpa [h2] using hf⟩⟩,
    ⟨rfl, rfl, rfl⟩⟩

end

end PostTaoBridge.OddCSubUnitSummabilityAndMahlerTailCore

/- APAF Bioinformatics | OddCSubUnitSummabilityAndMahlerTailCore.lean | Approved | 2026-12-24 -/
