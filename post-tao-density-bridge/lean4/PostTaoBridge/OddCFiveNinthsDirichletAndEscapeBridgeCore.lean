/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityBase
import PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityCore
import PostTaoBridge.OddCEntryAtomPowAndDirichletCeilingCore
import PostTaoBridge.OddCMacroOneTailBackwardTreeAndHalfPlusEscapeCore

/-!
# Odd-`c` `5/9` Dirichlet Divergence, `3 ∣ b` Dichotomy, & Escape Bridge (`PT #310`)

Zero-`PT #298`, zero-legacy-hub structural bridge uniting `PT #305`, `PT #308`, and `PT #309`:

1. **Exact finite-`N` Abel summation for `α`-power counting functions (`0 < α ≤ 1`):**
   `dirichletWeight_eq_abel_sum`, `dirichletWeight_ge_of_pow_count_critical` (`σ = α`),
   and `dirichletWeight_ge_of_pow_count_subcritical` (`0 < σ < α`), proved purely via
   elementary `Real.log_le_sub_one_of_pos`, `Real.add_one_le_exp`, and weighted AM-GM.
2. **Unconditional `σ ∈ [0, 5/9]` basin divergence (breaking `σ = 1/2`):**
   `odd_c_basin_dirichletWeight_tendsto_atTop_of_le_five_ninths` for every odd `c ≥ 1`
   (`3 ∤ c`) and every bottom `b ≥ c` (`3 ∤ b`), with explicit finite-`N` lower bounds
   at `σ = 1/2` and `σ = 5/9` (and sharper constant `2200` for `b > 4c`).
3. **Sharp `3 ∣ b` finite-sum dichotomy:**
   `odd_c_basin_dirichlet_dichotomy_div3`, separating `3 ∣ b`
   (`dirichletWeight = b^(-σ)` constant for all `N ≥ b`) from `3 ∤ b` (divergent for
   every `0 ≤ σ ≤ 5/9`).
4. **Scale-invariant drop-ratio multi-orbit escape cap & `PT #305` composition:**
   `odd_c_drop_ratio_five_ninths_multi_orbit_cap` (with `2200` refinement for `B > 4c`),
   `dirichletNorm_five_ninths_le` (`dirichletNorm (5/9) N ≤ (9/4) * N^(4/9)`), and
   `odd_c_pt305_sharpened_escape_count_cap` above `exp((log N)^τ)`.
5. **Non-vacuity & foil witnesses (`3x + 5` `b = 23 > 4 * 5`, `3x + 1` `b = 1` vs `b = 3`
   non-bottom, `3x + 3` scaling ideal):** `pt310_nonvacuity_and_foil_witnesses` and
   principal declaration `#310`: `odd_c_five_ninths_dirichlet_and_escape_bridge_core`.

Honest scope note: does NOT prove Tao's `σ = 1` logarithmic-density divergence on
individual basins, does NOT prove `r * k = O(1)` unconditionally, and does NOT claim
`5x + 1` fails `σ = 5/9` (`collatz_conjecture_closed = false`).
Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCFiveNinthsDirichletAndEscapeBridgeCore

open scoped BigOperators Classical Topology
open Filter Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCCeilingAndEscapeBridgeBase
open PostTaoBridge.OddCCeilingAndEscapeBridgeCore
open PostTaoBridge.OddCAboveMinBackwardTreeBase
open PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityBase
open PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityCore
open PostTaoBridge.OddCEntryAtomPowAndDirichletCeilingCore
open PostTaoBridge.OddCMacroOneTailBackwardTreeAndHalfPlusEscapeCore

/-! ## 1. Elementary Power Inequalities & General `α`-Power Abel Summation -/

/-- Exact finite-`N` Abel summation identity for `dirichletWeight`. -/
theorem dirichletWeight_eq_abel_sum (S : Set ℕ) (σ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    dirichletWeight S σ N =
      (natCount S N : ℝ) * (N : ℝ) ^ (-σ) +
        ∑ n ∈ Finset.Ico 1 N,
          (natCount S n : ℝ) * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty, add_zero, Nat.cast_one, Real.one_rpow, mul_one]
    unfold dirichletWeight natCount
    rw [show Finset.Ico (1 : ℕ) 2 = {1} by decide, Finset.sum_singleton, Finset.filter_singleton]
    by_cases h : (1 : ℕ) ∈ S <;> simp [h]
  | succ k hk ih =>
    have hw : dirichletWeight S σ (k + 1) =
        dirichletWeight S σ k + if k + 1 ∈ S then ((k + 1 : ℕ) : ℝ) ^ (-σ) else 0 := by
      unfold dirichletWeight; rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
    have hc : (natCount S (k + 1) : ℝ) =
        (natCount S k : ℝ) + if k + 1 ∈ S then 1 else 0 := by
      unfold natCount
      have hset : Finset.Ico 1 (k + 2) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hset, Finset.filter_insert]
      by_cases h : k + 1 ∈ S
      · have hnot : k + 1 ∉ (Finset.Ico 1 (k + 1)).filter (· ∈ S) := fun hm => by
          have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2; omega
        simp only [h, ↓reduceIte, Finset.card_insert_of_notMem hnot]; push_cast; ring
      · simp [h]
    rw [hw, ih, hc, Finset.sum_Ico_succ_top hk]
    split_ifs <;> ring

/-- Elementary lower bound `n^(-σ) - (n + 1)^(-σ) ≥ σ * (n + 1)^(-σ - 1)` for `σ ≥ 0`, `n ≥ 1`. -/
lemma rpow_neg_diff_ge {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ} (hn : 1 ≤ n) :
    σ * ((n + 1 : ℕ) : ℝ) ^ (-σ - 1) ≤ (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + 1 by omega)
  have hlog : Real.log ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ -(1 / ((n + 1 : ℕ) : ℝ)) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hn_pos hm_pos)
    have heq : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 / ((n + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp [hm_pos.ne']; ring
    linarith
  have hexp : 1 + σ / ((n + 1 : ℕ) : ℝ) ≤ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ σ := by
    have h1 : σ / ((n + 1 : ℕ) : ℝ) ≤ -σ * Real.log ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left hlog hσ
      have hrew : σ * -(1 / ((n + 1 : ℕ) : ℝ)) = -(σ / ((n + 1 : ℕ) : ℝ)) := by ring
      linarith
    have h2 : Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) = -Real.log ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      rw [← Real.log_inv, inv_div]
    calc 1 + σ / ((n + 1 : ℕ) : ℝ)
        ≤ Real.exp (σ / ((n + 1 : ℕ) : ℝ)) := by linarith [Real.add_one_le_exp (σ / ((n + 1 : ℕ) : ℝ))]
      _ ≤ Real.exp (σ * Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ))) :=
          Real.exp_le_exp.mpr (by rw [h2]; linarith)
      _ = (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ σ := by
          rw [Real.rpow_def_of_pos (div_pos hm_pos hn_pos), mul_comm]
  have hmul := mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hm_pos.le (-σ))
  have hl : (1 + σ / ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-σ) =
      ((n + 1 : ℕ) : ℝ) ^ (-σ) + σ * ((n + 1 : ℕ) : ℝ) ^ (-σ - 1) := by
    rw [add_mul, one_mul, show ((n + 1 : ℕ) : ℝ) ^ (-σ - 1) =
        ((n + 1 : ℕ) : ℝ) ^ (-σ) * ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) by
      rw [← Real.rpow_add hm_pos]; congr 1, Real.rpow_neg_one]
    ring
  have hr : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ σ * ((n + 1 : ℕ) : ℝ) ^ (-σ) = (n : ℝ) ^ (-σ) := by
    rw [Real.div_rpow hm_pos.le hn_pos.le, div_mul_eq_mul_div,
      ← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero, one_div,
      ← Real.rpow_neg hn_pos.le]
  linarith

/-- Lower bound `(1/2) * (n + 1)^α ≤ n^α` for `0 < α ≤ 1` and `n ≥ 1`. -/
lemma half_mul_succ_rpow_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ α ≤ (n : ℝ) ^ α := by
  have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + 1 by omega)
  have hrat : (1 / 2 : ℝ) ≤ (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hm_pos]
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast; linarith
  have hpow : (1 / 2 : ℝ) ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ α :=
    calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 / 2 : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα1
      _ ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ α := Real.rpow_le_rpow (by norm_num) hrat hα0.le
  have hm := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hm_pos.le α)
  rw [Real.div_rpow (Nat.cast_nonneg n) hm_pos.le,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hm_pos α).ne'] at hm
  exact hm

/-- Elementary concavity bound `(1 + x)^β ≤ 1 + β * x` for `x ≥ 0` and `0 < β ≤ 1`. -/
lemma one_add_rpow_le {β x : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hx : 0 ≤ x) :
    (1 + x) ^ β ≤ 1 + β * x := by
  have h := Real.geom_mean_le_arith_mean2_weighted hβ0.le (by linarith : 0 ≤ 1 - β)
    (by linarith : 0 ≤ 1 + x) (by norm_num : (0 : ℝ) ≤ 1) (by ring : β + (1 - β) = 1)
  simp only [Real.one_rpow, mul_one] at h
  linarith

/-- Integral-comparison bound `dirichletNorm (5/9) N ≤ (9/4) * N^(4/9)` for all `N ≥ 1`. -/
theorem dirichletNorm_five_ninths_le {N : ℕ} (hN : 1 ≤ N) :
    dirichletNorm ((5 : ℝ) / 9) N ≤ (9 / 4 : ℝ) * (N : ℝ) ^ ((4 : ℝ) / 9) := by
  induction N, hN using Nat.le_induction with
  | base =>
    unfold dirichletNorm
    rw [show Finset.Ico (1 : ℕ) 2 = {1} by decide, Finset.sum_singleton]
    norm_num
  | succ k hk ih =>
    have hsucc : dirichletNorm ((5 : ℝ) / 9) (k + 1) =
        dirichletNorm ((5 : ℝ) / 9) k + ((k + 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 9) := by
      unfold dirichletNorm; rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
      congr 2; norm_num
    have hm_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + 1 by omega)
    have hstep_base : ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ ((4 : ℝ) / 9) ≤
        1 - (4 / 9 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      have hgm := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 4 / 9)
        (by norm_num : (0 : ℝ) ≤ 5 / 9) (div_nonneg (Nat.cast_nonneg k) hm_pos.le)
        (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (4 / 9 : ℝ) + 5 / 9 = 1)
      simp only [Real.one_rpow, mul_one] at hgm
      have hrew : (4 / 9 : ℝ) * ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) + 5 / 9 =
          1 - (4 / 9 : ℝ) / ((k + 1 : ℕ) : ℝ) := by push_cast; field_simp [hm_pos.ne']; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hstep_base (Real.rpow_nonneg hm_pos.le ((4 : ℝ) / 9))
    rw [Real.div_rpow (Nat.cast_nonneg k) hm_pos.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hm_pos _).ne', sub_mul, one_mul,
      show (4 / 9 : ℝ) / ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 9) =
          (4 / 9 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 9) by
        rw [show (-(5 : ℝ) / 9) = (4 : ℝ) / 9 - 1 by norm_num, Real.rpow_sub hm_pos, Real.rpow_one]
        field_simp [hm_pos.ne']] at hmul
    rw [hsucc]; linarith

/-- Common Abel-summation lower bound for any `α`-power counting lower bound (`0 < σ ≤ α ≤ 1`). -/
private lemma abel_pow_sum_lb {S : Set ℕ} {α σ c₀ : ℝ} {N₀ N : ℕ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hσ0 : 0 < σ) (hc0 : 0 ≤ c₀) (hN₀ : 1 ≤ N₀) (hN : N₀ ≤ N)
    (hlb : ∀ n, N₀ ≤ n → n ≤ N → c₀ * (n : ℝ) ^ α ≤ (natCount S n : ℝ)) :
    c₀ * ((N : ℝ) ^ (α - σ) + (σ / 2) * ∑ n ∈ Finset.Ico N₀ N, ((n + 1 : ℕ) : ℝ) ^ (α - σ - 1)) ≤
      dirichletWeight S σ N := by
  have hN1 : 1 ≤ N := le_trans hN₀ hN
  rw [dirichletWeight_eq_abel_sum S σ hN1]
  have htop : c₀ * (N : ℝ) ^ (α - σ) ≤ (natCount S N : ℝ) * (N : ℝ) ^ (-σ) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    calc c₀ * (N : ℝ) ^ (α - σ)
        = (c₀ * (N : ℝ) ^ α) * (N : ℝ) ^ (-σ) := by
          rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2
      _ ≤ (natCount S N : ℝ) * (N : ℝ) ^ (-σ) :=
          mul_le_mul_of_nonneg_right (hlb N hN le_rfl) (by positivity)
  have hdrop : ∑ n ∈ Finset.Ico N₀ N, (natCount S n : ℝ) * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) ≤
      ∑ n ∈ Finset.Ico 1 N, (natCount S n : ℝ) * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hN₀) fun n hn _ =>
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos
        (by exact_mod_cast (Finset.mem_Ico.mp hn).1) (by push_cast; linarith) (by linarith)))
  have hterm : c₀ * ((σ / 2) * ∑ n ∈ Finset.Ico N₀ N, ((n + 1 : ℕ) : ℝ) ^ (α - σ - 1)) ≤
      ∑ n ∈ Finset.Ico N₀ N, (natCount S n : ℝ) * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
    rw [mul_left_comm c₀, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.mp hn
    have hn1 : 1 ≤ n := le_trans hN₀ hn_lo
    have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + 1 by omega)
    have hdiff := rpow_neg_diff_ge hσ0.le hn1
    have hfac : (σ / 2) * ((n + 1 : ℕ) : ℝ) ^ (α - σ - 1) ≤
        (n : ℝ) ^ α * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) :=
      calc (σ / 2) * ((n + 1 : ℕ) : ℝ) ^ (α - σ - 1)
          = ((1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ α) * (σ * ((n + 1 : ℕ) : ℝ) ^ (-σ - 1)) := by
            rw [show α - σ - 1 = α + (-σ - 1) by ring, Real.rpow_add hm_pos]; ring
        _ ≤ _ := mul_le_mul (half_mul_succ_rpow_le hα0 hα1 hn1) hdiff (by positivity) (by positivity)
    calc (σ / 2) * (c₀ * ((n + 1 : ℕ) : ℝ) ^ (α - σ - 1))
        = c₀ * ((σ / 2) * ((n + 1 : ℕ) : ℝ) ^ (α - σ - 1)) := by ring
      _ ≤ c₀ * ((n : ℝ) ^ α * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ))) := mul_le_mul_of_nonneg_left hfac hc0
      _ = (c₀ * (n : ℝ) ^ α) * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hlb n hn_lo hn_hi.le) (le_trans (by positivity) hdiff)
  linarith

/-- **Critical finite-`N` Abel summation lower bound (`σ = α`, `0 < α ≤ 1`).** -/
theorem dirichletWeight_ge_of_pow_count_critical {S : Set ℕ} {α c₀ : ℝ} {N₀ N : ℕ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hc0 : 0 ≤ c₀) (hN₀ : 1 ≤ N₀) (hN : N₀ ≤ N)
    (hlb : ∀ n, N₀ ≤ n → n ≤ N → c₀ * (n : ℝ) ^ α ≤ (natCount S n : ℝ)) :
    c₀ * (1 + (α / 2) * Real.log (((N + 1 : ℕ) : ℝ) / ((N₀ + 1 : ℕ) : ℝ))) ≤
      dirichletWeight S α N := by
  have hbase := abel_pow_sum_lb hα0 hα1 hα0 hc0 hN₀ hN hlb
  have hlog_tele : ∀ m : ℕ, N₀ ≤ m → Real.log (((m + 1 : ℕ) : ℝ) / ((N₀ + 1 : ℕ) : ℝ)) ≤
      ∑ n ∈ Finset.Ico N₀ m, ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, Real.rpow_neg_one]
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + 1 by omega)
      have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + 2 by omega)
      have h0 : (0 : ℝ) < ((N₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N₀ + 1 by omega)
      have hstep : Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := by
        have h := Real.log_le_sub_one_of_pos (div_pos hk2 hk1)
        have heq : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast; field_simp [hk1.ne']; ring
        linarith
      have hadd : Real.log (((k + 2 : ℕ) : ℝ) / ((N₀ + 1 : ℕ) : ℝ)) =
          Real.log (((k + 1 : ℕ) : ℝ) / ((N₀ + 1 : ℕ) : ℝ)) + Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        rw [← Real.log_mul (div_pos hk1 h0).ne' (div_pos hk2 hk1).ne']; congr 1; field_simp [hk1.ne', h0.ne']
      linarith
  rw [sub_self, Real.rpow_zero, show (0 : ℝ) - 1 = -1 by norm_num] at hbase
  exact (mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left (hlog_tele N hN) (by linarith : 0 ≤ α / 2)]) hc0).trans hbase

/-- **Subcritical finite-`N` Abel summation lower bound (`0 < σ < α ≤ 1`).** -/
theorem dirichletWeight_ge_of_pow_count_subcritical {S : Set ℕ} {α σ c₀ : ℝ} {N₀ N : ℕ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hσ0 : 0 < σ) (hσα : σ < α) (hc0 : 0 ≤ c₀) (hN₀ : 1 ≤ N₀) (hN : N₀ ≤ N)
    (hlb : ∀ n, N₀ ≤ n → n ≤ N → c₀ * (n : ℝ) ^ α ≤ (natCount S n : ℝ)) :
    c₀ * ((N : ℝ) ^ (α - σ) + (σ / (2 * (α - σ))) * (((N + 1 : ℕ) : ℝ) ^ (α - σ) - ((N₀ + 1 : ℕ) : ℝ) ^ (α - σ))) ≤
      dirichletWeight S σ N := by
  have hbase := abel_pow_sum_lb hα0 hα1 hσ0 hc0 hN₀ hN hlb
  set β : ℝ := α - σ
  have hβ0 : 0 < β := by linarith
  have hβ1 : β ≤ 1 := by linarith
  have htele : ∀ m : ℕ, N₀ ≤ m → (((m + 1 : ℕ) : ℝ) ^ β - ((N₀ + 1 : ℕ) : ℝ) ^ β) / β ≤
      ∑ n ∈ Finset.Ico N₀ m, ((n + 1 : ℕ) : ℝ) ^ (β - 1) := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk]
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + 1 by omega)
      have hmul := mul_le_mul_of_nonneg_right (one_add_rpow_le hβ0 hβ1 (show (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) by positivity)) (Real.rpow_nonneg hk1.le β)
      have hl : (1 + 1 / ((k + 1 : ℕ) : ℝ)) ^ β * ((k + 1 : ℕ) : ℝ) ^ β = ((k + 2 : ℕ) : ℝ) ^ β := by
        rw [← Real.mul_rpow (by positivity) hk1.le]; congr 1; push_cast; field_simp [hk1.ne']; ring
      have hr : (1 + β * (1 / ((k + 1 : ℕ) : ℝ))) * ((k + 1 : ℕ) : ℝ) ^ β =
          ((k + 1 : ℕ) : ℝ) ^ β + β * ((k + 1 : ℕ) : ℝ) ^ (β - 1) := by
        rw [add_mul, one_mul, show ((k + 1 : ℕ) : ℝ) ^ (β - 1) =
            ((k + 1 : ℕ) : ℝ) ^ β * ((k + 1 : ℕ) : ℝ) ^ (-1 : ℝ) by rw [← Real.rpow_add hk1]; congr 1, Real.rpow_neg_one]; ring
      have hstep : (((k + 2 : ℕ) : ℝ) ^ β - ((k + 1 : ℕ) : ℝ) ^ β) / β ≤ ((k + 1 : ℕ) : ℝ) ^ (β - 1) := by
        rw [div_le_iff₀ hβ0]; linarith
      have hadd : (((k + 2 : ℕ) : ℝ) ^ β - ((N₀ + 1 : ℕ) : ℝ) ^ β) / β =
          (((k + 1 : ℕ) : ℝ) ^ β - ((N₀ + 1 : ℕ) : ℝ) ^ β) / β + (((k + 2 : ℕ) : ℝ) ^ β - ((k + 1 : ℕ) : ℝ) ^ β) / β := by ring
      linarith
  have hmul_s := mul_le_mul_of_nonneg_left (htele N hN) (by linarith : 0 ≤ σ / 2)
  have hrew : (σ / 2) * ((((N + 1 : ℕ) : ℝ) ^ β - ((N₀ + 1 : ℕ) : ℝ) ^ β) / β) =
      (σ / (2 * β)) * (((N + 1 : ℕ) : ℝ) ^ β - ((N₀ + 1 : ℕ) : ℝ) ^ β) := by ring
  exact (mul_le_mul_of_nonneg_left (by linarith : (N : ℝ) ^ β + (σ / (2 * β)) * (((N + 1 : ℕ) : ℝ) ^ β - ((N₀ + 1 : ℕ) : ℝ) ^ β) ≤
    (N : ℝ) ^ β + (σ / 2) * ∑ n ∈ Finset.Ico N₀ N, ((n + 1 : ℕ) : ℝ) ^ (β - 1)) hc0).trans hbase

/-! ## 2. Unconditional `σ ≤ 5/9` Basin Divergence & Sharp `3 ∣ b` Dichotomy -/

private lemma basin_natCount_ge_five_ninths {c b n K : ℕ} (hK : 1 ≤ K)
    (hb_pos : 1 ≤ b)
    (htree : (n : ℝ) ^ ((5 : ℝ) / 9) ≤ (K : ℝ) * (b : ℝ) ^ ((5 : ℝ) / 9) *
      (natCount {y : ℕ | y % 2 = 1 ∧ SyrReachesAsMinC c b y} n : ℝ)) :
    (1 / ((K : ℝ) * (b : ℝ) ^ ((5 : ℝ) / 9))) * (n : ℝ) ^ ((5 : ℝ) / 9) ≤
      (natCount {y : ℕ | y % 2 = 1 ∧ SyrReachesAsMinC c b y} n : ℝ) := by
  have hden : (0 : ℝ) < (K : ℝ) * (b : ℝ) ^ ((5 : ℝ) / 9) := by positivity
  rw [one_div_mul_eq_div, div_le_iff₀ hden]; linarith

/-- Explicit finite-`N` critical `σ = 5/9` basin lower bound (`K_pos = 20000`, `2200` if `b > 4c`). -/
theorem odd_c_basin_dirichletWeight_ge_five_ninths {c b N : ℕ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hb_bot : IsSyrBottomC c b) (hb3 : b % 3 ≠ 0) (hcb : c ≤ b) (hN : b ≤ N) :
    (1 / (20000 * (b : ℝ) ^ ((5 : ℝ) / 9))) *
      (1 + (5 / 18 : ℝ) * Real.log (((N + 1 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ))) ≤
      dirichletWeight {y : ℕ | y % 2 = 1 ∧ SyrReachesAsMinC c b y} ((5 : ℝ) / 9) N := by
  have h := dirichletWeight_ge_of_pow_count_critical (S := {y : ℕ | y % 2 = 1 ∧ SyrReachesAsMinC c b y})
    (α := (5 : ℝ) / 9) (c₀ := 1 / (20000 * (b : ℝ) ^ ((5 : ℝ) / 9))) (N₀ := b) (N := N)
    (by norm_num) (by norm_num) (by positivity) hb_bot.2.1 hN
    (fun n hn _ => basin_natCount_ge_five_ninths (by decide) hb_bot.2.1
      (by simpa [natCount] using aboveMin_macro_tree_card_ge_five_ninths hc_odd hc3 hb_bot hb3 hcb hn))
  simpa [show ((5 : ℝ) / 9) / 2 = (5 / 18 : ℝ) by norm_num] using h

/-- Explicit finite-`N` `L^2` (`σ = 1/2`) basin lower bound (`Ω(b^(-5/9) N^(1/18))`). -/
theorem odd_c_basin_dirichletWeight_ge_half {c b N : ℕ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hb_bot : IsSyrBottomC c b) (hb3 : b % 3 ≠ 0) (hcb : c ≤ b) (hN : b ≤ N) :
    (1 / (20000 * (b : ℝ) ^ ((5 : ℝ) / 9))) *
      ((N : ℝ) ^ ((1 : ℝ) / 18) +
        (9 / 2 : ℝ) * (((N + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 18) - ((b + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 18))) ≤
      dirichletWeight {y : ℕ | y % 2 = 1 ∧ SyrReachesAsMinC c b y} ((1 : ℝ) / 2) N := by
  have h := dirichletWeight_ge_of_pow_count_subcritical (S := {y : ℕ | y % 2 = 1 ∧ SyrReachesAsMinC c b y})
    (α := (5 : ℝ) / 9) (σ := (1 : ℝ) / 2) (c₀ := 1 / (20000 * (b : ℝ) ^ ((5 : ℝ) / 9)))
    (N₀ := b) (N := N) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity)
    hb_bot.2.1 hN
    (fun n hn _ => basin_natCount_ge_five_ninths (by decide) hb_bot.2.1
      (by simpa [natCount] using aboveMin_macro_tree_card_ge_five_ninths hc_odd hc3 hb_bot hb3 hcb hn))
  rw [show (5 : ℝ) / 9 - 1 / 2 = (1 : ℝ) / 18 by norm_num,
    show ((1 : ℝ) / 2) / (2 * ((1 : ℝ) / 18)) = (9 / 2 : ℝ) by norm_num] at h
  exact h

/-- **Unconditional divergence to `+∞` for every `0 ≤ σ ≤ 5/9` (breaking `σ = 1/2`):**
    holds for every odd `c ≥ 1` (`3 ∤ c`) and every bottom `b ≥ c` (`3 ∤ b`). -/
theorem odd_c_basin_dirichletWeight_tendsto_atTop_of_le_five_ninths
    {c b : ℕ} {σ : ℝ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hb_bot : IsSyrBottomC c b) (hb3 : b % 3 ≠ 0) (hcb : c ≤ b)
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ (5 : ℝ) / 9) :
    Filter.Tendsto
      (fun N : ℕ => dirichletWeight {y : ℕ | y % 2 = 1 ∧ SyrReachesAsMinC c b y} σ N)
      Filter.atTop Filter.atTop := by
  set S : Set ℕ := {y : ℕ | y % 2 = 1 ∧ SyrReachesAsMinC c b y}
  set c₀ : ℝ := 1 / (20000 * (b : ℝ) ^ ((5 : ℝ) / 9))
  have hc0_pos : 0 < c₀ := by have : 0 < b := hb_bot.2.1; positivity
  have hlb_all : ∀ n, b ≤ n → c₀ * (n : ℝ) ^ ((5 : ℝ) / 9) ≤ (natCount S n : ℝ) := fun n hn =>
    basin_natCount_ge_five_ninths (by decide) hb_bot.2.1
      (by simpa [natCount] using aboveMin_macro_tree_card_ge_five_ninths hc_odd hc3 hb_bot hb3 hcb hn)
  rcases eq_or_lt_of_le hσ0 with rfl | hσ_pos
  · have ht : Filter.Tendsto (fun N : ℕ => c₀ * (N : ℝ) ^ ((5 : ℝ) / 9)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hc0_pos
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 9)).comp tendsto_natCast_atTop_atTop)
    refine tendsto_atTop_mono' Filter.atTop ?_ ht
    filter_upwards [Filter.eventually_ge_atTop b] with N hN
    have heq : dirichletWeight S 0 N = (natCount S N : ℝ) := by
      unfold dirichletWeight natCount; simp only [neg_zero, Real.rpow_zero, Finset.sum_boole]
      congr 1; congr 1; ext x; simp
    rw [heq]; exact hlb_all N hN
  · rcases eq_or_lt_of_le hσ with rfl | hσ_lt
    · have hlog : Filter.Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ))
          Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_div_const (by exact_mod_cast (show 0 < b + 1 by omega))
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have ht : Filter.Tendsto
          (fun N : ℕ => c₀ * (1 + (5 / 18 : ℝ) * Real.log (((N + 1 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ))))
          Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop hc0_pos
          (Filter.tendsto_atTop_add_const_left _ 1
            (Filter.Tendsto.const_mul_atTop (by norm_num) (Real.tendsto_log_atTop.comp hlog)))
      refine tendsto_atTop_mono' Filter.atTop ?_ ht
      filter_upwards [Filter.eventually_ge_atTop b] with N hN
      exact odd_c_basin_dirichletWeight_ge_five_ninths hc_odd hc3 hb_bot hb3 hcb hN
    · have hβ_pos : 0 < (5 : ℝ) / 9 - σ := by linarith
      have ht : Filter.Tendsto (fun N : ℕ => c₀ * (N : ℝ) ^ ((5 : ℝ) / 9 - σ))
          Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop hc0_pos
          ((tendsto_rpow_atTop hβ_pos).comp tendsto_natCast_atTop_atTop)
      refine tendsto_atTop_mono' Filter.atTop ?_ ht
      filter_upwards [Filter.eventually_ge_atTop b] with N hN
      have hsub := dirichletWeight_ge_of_pow_count_subcritical (S := S) (α := (5 : ℝ) / 9)
        (σ := σ) (c₀ := c₀) (N₀ := b) (N := N) (by norm_num) (by norm_num) hσ_pos hσ_lt
        hc0_pos.le hb_bot.2.1 hN (fun n hn _ => hlb_all n hn)
      have hdiff_nn : 0 ≤ ((N + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 9 - σ) - ((b + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 9 - σ) :=
        sub_nonneg.mpr (Real.rpow_le_rpow (Nat.cast_nonneg _)
          (by exact_mod_cast Nat.add_le_add_right hN 1) hβ_pos.le)
      have hterm_nn : 0 ≤ (σ / (2 * ((5 : ℝ) / 9 - σ))) *
          (((N + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 9 - σ) - ((b + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 9 - σ)) :=
        mul_nonneg (by positivity) hdiff_nn
      exact (mul_le_mul_of_nonneg_left (by linarith) hc0_pos.le).trans hsub

private lemma dirichletWeight_eq_filter_sum (S : Set ℕ) (σ : ℝ) (N : ℕ) :
    dirichletWeight S σ N = ∑ n ∈ (Finset.Ico 1 (N + 1)).filter (· ∈ S), (n : ℝ) ^ (-σ) := by
  unfold dirichletWeight
  rw [Finset.sum_filter]

/-- Exact constant `dirichletWeight = b^(-σ)` for any `3 ∣ b` bottom when `3 ∤ c`. -/
theorem odd_c_basin_dirichletWeight_eq_of_div3 {c b N : ℕ} (σ : ℝ)
    (hc3 : c % 3 ≠ 0) (hb_bot : IsSyrBottomC c b) (hb3 : 3 ∣ b) (hN : b ≤ N) :
    dirichletWeight {y : ℕ | y % 2 = 1 ∧ SyrReachesAsMinC c b y} σ N = (b : ℝ) ^ (-σ) := by
  have heq : (Finset.Ico 1 (N + 1)).filter (· ∈ {y : ℕ | y % 2 = 1 ∧ SyrReachesAsMinC c b y}) = {b} := by
    ext y; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hy1, _⟩, _, ⟨⟨j, hj⟩, _⟩⟩
      cases j with
      | zero => simpa using hj
      | succ j' =>
        rw [Function.iterate_succ_apply'] at hj
        have hnot3 := syrOddStepC_not_dvd_three hc3 (syrOddStepC_iterate_pos (c := c) hy1 j')
        rw [hj] at hnot3; exact (hnot3 (Nat.mod_eq_zero_of_dvd hb3)).elim
    · rintro rfl; exact ⟨⟨hb_bot.2.1, by omega⟩, hb_bot.1, ⟨⟨0, rfl⟩, hb_bot.2.2⟩⟩
  rw [dirichletWeight_eq_filter_sum]
  exact (Finset.sum_congr (by ext y; simpa using Finset.ext_iff.mp heq y) fun _ _ => rfl).trans
    (Finset.sum_singleton _ _)

/-- **Sharp `3 ∣ b` finite-sum vs divergence dichotomy (`0 ≤ σ ≤ 5/9`).** -/
theorem odd_c_basin_dirichlet_dichotomy_div3
    {c b : ℕ} {σ : ℝ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hb_bot : IsSyrBottomC c b)
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ (5 : ℝ) / 9) :
    (3 ∣ b → ∀ N : ℕ, b ≤ N →
      dirichletWeight {y : ℕ | y % 2 = 1 ∧ SyrReachesAsMinC c b y} σ N = (b : ℝ) ^ (-σ)) ∧
    (b % 3 ≠ 0 → c ≤ b →
      Filter.Tendsto
        (fun N : ℕ => dirichletWeight {y : ℕ | y % 2 = 1 ∧ SyrReachesAsMinC c b y} σ N)
        Filter.atTop Filter.atTop) :=
  ⟨fun hb3 _ hN => odd_c_basin_dirichletWeight_eq_of_div3 σ hc3 hb_bot hb3 hN,
   fun hb3 hcb => odd_c_basin_dirichletWeight_tendsto_atTop_of_le_five_ninths hc_odd hc3 hb_bot hb3 hcb hσ0 hσ⟩

/-! ## 3. Scale-Invariant Drop-Ratio Escape Cap & `PT #305` Composition -/

/-- Extracts `r * k` distinct `3 ∤ b` octave bottoms from `r` pairwise-disjoint non-repeating orbits. -/
private lemma exists_octave_bottoms_finset {c r B k : ℕ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (xs : Fin r → ℕ)
    (hodd : ∀ i, xs i % 2 = 1) (hpos : ∀ i, 1 ≤ xs i) (hbd : ∀ i, max (xs i) c ≤ B)
    (hinj : ∀ i s t, (syrOddStepC c)^[s] (xs i) = (syrOddStepC c)^[t] (xs i) → s = t)
    (hdisj : ∀ i j, i ≠ j → ∀ s t, (syrOddStepC c)^[s] (xs i) ≠ (syrOddStepC c)^[t] (xs j)) :
    ∃ S : Finset ℕ, S.card = r * k ∧
      ∀ b ∈ S, B < b ∧ b ≤ B * 2 ^ k ∧ IsSyrBottomC c b ∧ b % 3 ≠ 0 ∧ c ≤ b := by
  have hpick : ∀ p : Fin r × Fin k,
      ∃ b : ℕ, B * 2 ^ p.2.1 < b ∧ b ≤ B * 2 ^ (p.2.1 + 1) ∧ IsSyrBottomC c b ∧
        b % 3 ≠ 0 ∧ c ≤ b ∧ ∃ t : ℕ, (syrOddStepC c)^[t] (xs p.1) = b := by
    rintro ⟨i, j⟩
    let M := B * 2 ^ j.1
    have hM_ge : max (xs i) c ≤ M := (hbd i).trans (Nat.le_mul_of_pos_right B (Nat.two_pow_pos j.1))
    obtain ⟨b, hb_gt, hb_le, hb_bot, t, ht⟩ :=
      exists_bottom_in_octave_of_nonrepeating hc_odd (hodd i) (hpos i) (hinj i) hM_ge
    have ht_pos : 1 ≤ t := by
      by_contra h0; rw [show t = 0 by omega, Function.iterate_zero, id] at ht
      have : xs i ≤ M := le_trans (le_max_left _ _) hM_ge; omega
    have hb3 : b % 3 ≠ 0 := by
      obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      rw [Function.iterate_succ_apply'] at ht; rw [← ht]
      exact syrOddStepC_not_dvd_three hc3 (syrOddStepC_iterate_pos (hpos i) t')
    have hcb : c ≤ b := le_trans (le_trans (le_max_right _ _) hM_ge) hb_gt.le
    have hb_up : b ≤ B * 2 ^ (j.1 + 1) := by
      have : 2 * M = B * 2 ^ (j.1 + 1) := by dsimp [M]; rw [pow_succ]; ring
      omega
    exact ⟨b, hb_gt, hb_up, hb_bot, hb3, hcb, t, ht⟩
  let bOf : Fin r × Fin k → ℕ := fun p => Classical.choose (hpick p)
  have hbSpec : ∀ p, B * 2 ^ p.2.1 < bOf p ∧ bOf p ≤ B * 2 ^ (p.2.1 + 1) ∧
      IsSyrBottomC c (bOf p) ∧ bOf p % 3 ≠ 0 ∧ c ≤ bOf p ∧
      ∃ t : ℕ, (syrOddStepC c)^[t] (xs p.1) = bOf p :=
    fun p => Classical.choose_spec (hpick p)
  have hb_inj : Function.Injective bOf := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    have hs₁ := hbSpec ⟨i₁, j₁⟩; have hs₂ := hbSpec ⟨i₂, j₂⟩
    by_cases hi : i₁ = i₂
    · subst hi
      have hj : j₁.1 = j₂.1 := by
        dsimp only at hs₁ hs₂
        rcases lt_trichotomy j₁.1 j₂.1 with hlt | he | hgt
        · have h1 : B * 2 ^ (j₁.1 + 1) ≤ B * 2 ^ j₂.1 :=
            Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hlt))
          exact (ne_of_lt (show bOf (i₁, j₁) < bOf (i₁, j₂) by linarith [hs₁.2.1, hs₂.1]) heq).elim
        · exact he
        · have h1 : B * 2 ^ (j₂.1 + 1) ≤ B * 2 ^ j₁.1 :=
            Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hgt))
          exact (ne_of_gt (show bOf (i₁, j₂) < bOf (i₁, j₁) by linarith [hs₂.2.1, hs₁.1]) heq).elim
      exact Prod.ext rfl (Fin.ext hj)
    · obtain ⟨t₁, ht₁⟩ := hs₁.2.2.2.2.2; obtain ⟨t₂, ht₂⟩ := hs₂.2.2.2.2.2
      exact (hdisj i₁ i₂ hi t₁ t₂ (ht₁.trans (heq.trans ht₂.symm))).elim
  refine ⟨Finset.univ.image bOf, ?_, fun b hb => ?_⟩
  · rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hb
    have hs := hbSpec p
    exact ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_right B (Nat.two_pow_pos p.2.1)) hs.1,
      hs.2.1.trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by decide) p.2.2)),
      hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩

/-- Helper bounding `1 + (5/18) * log((N + 1)/(B * 2^k + 1))` by a single basin's weighted sum. -/
private lemma log_factor_le_basin_sum {c b B k N K : ℕ} (hK : 1 ≤ K)
    (hb_bot : IsSyrBottomC c b) (hb_le : b ≤ B * 2 ^ k) (hN : B * 2 ^ k ≤ N)
    (htree : ∀ n, b ≤ n → (n : ℝ) ^ ((5 : ℝ) / 9) ≤ (K : ℝ) * (b : ℝ) ^ ((5 : ℝ) / 9) *
      (natCount {y : ℕ | y % 2 = 1 ∧ SyrReachesAsMinC c b y} n : ℝ)) :
    1 + (5 / 18 : ℝ) * Real.log (((N + 1 : ℕ) : ℝ) / ((B * 2 ^ k + 1 : ℕ) : ℝ)) ≤
      (K : ℝ) * (b : ℝ) ^ ((5 : ℝ) / 9) *
        ∑ y ∈ (Finset.Ico 1 (N + 1)).filter (fun y => y % 2 = 1 ∧ SyrReachesAsMinC c b y),
          (y : ℝ) ^ (-((5 : ℝ) / 9)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_bot.2.1
  have hden : (0 : ℝ) < (K : ℝ) * (b : ℝ) ^ ((5 : ℝ) / 9) := by positivity
  have hcrit := dirichletWeight_ge_of_pow_count_critical
    (S := {y : ℕ | y % 2 = 1 ∧ SyrReachesAsMinC c b y})
    (α := (5 : ℝ) / 9) (c₀ := 1 / ((K : ℝ) * (b : ℝ) ^ ((5 : ℝ) / 9))) (N₀ := b) (N := N)
    (by norm_num) (by norm_num) (by positivity) hb_bot.2.1 (le_trans hb_le hN)
    (fun n hn _ => basin_natCount_ge_five_ninths hK hb_bot.2.1 (htree n hn))
  have hlog_mono : Real.log (((N + 1 : ℕ) : ℝ) / ((B * 2 ^ k + 1 : ℕ) : ℝ)) ≤
      Real.log (((N + 1 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ)) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast (show 0 < b + 1 by omega)) (by exact_mod_cast Nat.add_le_add_right hb_le 1))
  have hmul := mul_le_mul_of_nonneg_left hcrit hden.le
  rw [← mul_assoc, mul_one_div_cancel hden.ne', one_mul,
    show ((5 : ℝ) / 9) / 2 = (5 / 18 : ℝ) by norm_num, dirichletWeight_eq_filter_sum] at hmul
  exact le_trans (by linarith) (hmul.trans_eq
    (congrArg ((K : ℝ) * (b : ℝ) ^ ((5 : ℝ) / 9) * ·) (Finset.sum_congr (by ext y; simp) fun _ _ => rfl)))

/-- **Scale-invariant drop-ratio multi-orbit escape cap (`σ = 5/9`, `K_pos = 20000`).** -/
theorem odd_c_drop_ratio_five_ninths_multi_orbit_cap {c r B k N T : ℕ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (xs : Fin r → ℕ)
    (hodd : ∀ i, xs i % 2 = 1) (hpos : ∀ i, 1 ≤ xs i) (hbd : ∀ i, max (xs i) c ≤ B)
    (hinj : ∀ i s t, (syrOddStepC c)^[s] (xs i) = (syrOddStepC c)^[t] (xs i) → s = t)
    (hdisj : ∀ i j, i ≠ j → ∀ s t, (syrOddStepC c)^[s] (xs i) ≠ (syrOddStepC c)^[t] (xs j))
    (hN : B * 2 ^ k ≤ N) :
    (r * k : ℝ) * (1 + (5 / 18 : ℝ) * Real.log (((N + 1 : ℕ) : ℝ) / ((B * 2 ^ k + 1 : ℕ) : ℝ))) ≤
      20000 * ∑ y ∈ Finset.Ico 1 (N + 1),
        ((finiteOrbitMinC c T y : ℕ) : ℝ) ^ ((5 : ℝ) / 9) / (y : ℝ) ^ ((5 : ℝ) / 9) := by
  obtain ⟨S, hScard, hS⟩ := exists_octave_bottoms_finset (k := k) hc_odd hc3 xs hodd hpos hbd hinj hdisj
  let basin : ℕ → Finset ℕ := fun b =>
    (Finset.Ico 1 (N + 1)).filter (fun y => y % 2 = 1 ∧ SyrReachesAsMinC c b y)
  have hbasin_disj : (S : Set ℕ).PairwiseDisjoint basin := fun b₁ _ b₂ _ hne =>
    Finset.disjoint_left.mpr fun y h1 h2 =>
      hne (syrReachesAsMinC_unique (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2)
  have hsub : S.biUnion basin ⊆ Finset.Ico 1 (N + 1) := fun y hy => by
    obtain ⟨b, _, hby⟩ := Finset.mem_biUnion.mp hy; exact (Finset.mem_filter.mp hby).1
  have hper : ∀ b ∈ S,
      1 + (5 / 18 : ℝ) * Real.log (((N + 1 : ℕ) : ℝ) / ((B * 2 ^ k + 1 : ℕ) : ℝ)) ≤
        20000 * ∑ y ∈ basin b,
          ((finiteOrbitMinC c T y : ℕ) : ℝ) ^ ((5 : ℝ) / 9) / (y : ℝ) ^ ((5 : ℝ) / 9) := fun b hb => by
    have ⟨_, hb_le, hb_bot, hb3, hcb⟩ := hS b hb
    have hlog := log_factor_le_basin_sum (K := 20000) (by decide) hb_bot hb_le hN
      (fun n hn => by simpa [natCount] using aboveMin_macro_tree_card_ge_five_ninths hc_odd hc3 hb_bot hb3 hcb hn)
    have hsum_le : (b : ℝ) ^ ((5 : ℝ) / 9) * ∑ y ∈ basin b, (y : ℝ) ^ (-((5 : ℝ) / 9)) ≤
        ∑ y ∈ basin b, ((finiteOrbitMinC c T y : ℕ) : ℝ) ^ ((5 : ℝ) / 9) / (y : ℝ) ^ ((5 : ℝ) / 9) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun y hy => ?_
      have hm := Finset.mem_filter.mp hy
      have hmin := b_le_finiteOrbitMinC_of_syr_min (T := T) hc_odd hm.2.1 (Finset.mem_Ico.mp hm.1).1 hm.2.2
      rw [Real.rpow_neg (Nat.cast_nonneg y), ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmin) (by norm_num)) (by positivity)
    rw [show ((20000 : ℕ) : ℝ) = 20000 by norm_num] at hlog; linarith
  calc (r * k : ℝ) * (1 + (5 / 18 : ℝ) * Real.log (((N + 1 : ℕ) : ℝ) / ((B * 2 ^ k + 1 : ℕ) : ℝ)))
      = ∑ _b ∈ S, (1 + (5 / 18 : ℝ) * Real.log (((N + 1 : ℕ) : ℝ) / ((B * 2 ^ k + 1 : ℕ) : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul, hScard]; push_cast; rfl
    _ ≤ 20000 * ∑ y ∈ S.biUnion basin,
          ((finiteOrbitMinC c T y : ℕ) : ℝ) ^ ((5 : ℝ) / 9) / (y : ℝ) ^ ((5 : ℝ) / 9) := by
        rw [Finset.sum_biUnion hbasin_disj, Finset.mul_sum]; exact Finset.sum_le_sum hper
    _ ≤ 20000 * ∑ y ∈ Finset.Ico 1 (N + 1),
          ((finiteOrbitMinC c T y : ℕ) : ℝ) ^ ((5 : ℝ) / 9) / (y : ℝ) ^ ((5 : ℝ) / 9) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)

/-- **Unconditional `PT #305` composition at `σ = 5/9` for orbits above `exp((log N)^τ)`.** -/
theorem odd_c_pt305_sharpened_escape_count_cap {c r B k N : ℕ} {τ : ℝ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hB_floor : Real.exp ((Real.log (N : ℝ)) ^ τ) ≤ (B : ℝ)) (xs : Fin r → ℕ)
    (hodd : ∀ i, xs i % 2 = 1) (hpos : ∀ i, 1 ≤ xs i) (hbd : ∀ i, max (xs i) c ≤ B)
    (hinj : ∀ i s t, (syrOddStepC c)^[s] (xs i) = (syrOddStepC c)^[t] (xs i) → s = t)
    (hdisj : ∀ i j, i ≠ j → ∀ s t, (syrOddStepC c)^[s] (xs i) ≠ (syrOddStepC c)^[t] (xs j))
    (hN : B * 2 ^ k ≤ N) :
    (r * k : ℝ) * (1 + (5 / 18 : ℝ) * Real.log (((N + 1 : ℕ) : ℝ) / ((B * 2 ^ k + 1 : ℕ) : ℝ))) ≤
      45000 *
        max (6 : ℝ) (Real.exp (c1Rate τ * (Real.log ((2 ^ (2 * dirichletShellThreshold c τ (5 / 9)) : ℕ) : ℝ)) ^ (τ / 2))) *
        (N : ℝ) ^ ((4 : ℝ) / 9) * ((B * 2 ^ k : ℕ) : ℝ) ^ ((5 : ℝ) / 9) *
        Real.exp (-c1Rate τ * (Real.log (N : ℝ)) ^ (τ / 2)) := by
  by_cases hrk : r = 0 ∨ k = 0
  · rcases hrk with rfl | rfl <;> simp only [Nat.cast_zero, zero_mul, mul_zero] <;> positivity
  push Not at hrk
  have hB1 : 1 ≤ B := le_trans (le_trans (hpos ⟨0, Nat.pos_of_ne_zero hrk.1⟩) (le_max_left _ _)) (hbd ⟨0, Nat.pos_of_ne_zero hrk.1⟩)
  have hN1 : 1 ≤ N := le_trans hB1 (le_trans (Nat.le_mul_of_pos_right B (Nat.two_pow_pos k)) hN)
  obtain ⟨S, hScard, hS⟩ := exists_octave_bottoms_finset (k := k) hc_odd hc3 xs hodd hpos hbd hinj hdisj
  set E : Set ℕ := collatzExceptionalSetC c (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))
  let basin : ℕ → Finset ℕ := fun b =>
    (Finset.Ico 1 (N + 1)).filter (fun y => y % 2 = 1 ∧ SyrReachesAsMinC c b y)
  have hbasin_disj : (S : Set ℕ).PairwiseDisjoint basin := fun b₁ _ b₂ _ hne =>
    Finset.disjoint_left.mpr fun y h1 h2 =>
      hne (syrReachesAsMinC_unique (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2)
  have hsub_E : S.biUnion basin ⊆ (Finset.Ico 1 (N + 1)).filter (· ∈ E) := fun y hy => by
    obtain ⟨b, hbS, hby⟩ := Finset.mem_biUnion.mp hy
    have hmem := Finset.mem_filter.mp hby
    have ⟨hy1, hyN⟩ := Finset.mem_Ico.mp hmem.1
    have ⟨hBb, _, _, _, _⟩ := hS b hbS
    have hmin_ge_b : b ≤ collatzOrbitMinC c y :=
      le_csInf ⟨y, 0, rfl⟩ fun _ ⟨t, ht⟩ => ht ▸ (stays_above_of_syr_min hc_odd hmem.2.1 hy1 hmem.2.2 le_rfl).1 t
    have hexp_le : Real.exp ((Real.log (y : ℝ)) ^ τ) ≤ (B : ℝ) :=
      (Real.exp_le_exp.mpr (Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast hy1))
        (Real.log_le_log (by exact_mod_cast hy1) (by exact_mod_cast (by omega : y ≤ N))) hτ0.le)).trans hB_floor
    exact Finset.mem_filter.mpr ⟨hmem.1, hy1, lt_of_le_of_lt hexp_le
      (lt_of_lt_of_le (Nat.cast_lt.mpr hBb : (B : ℝ) < (b : ℝ)) (Nat.cast_le.mpr hmin_ge_b))⟩
  have hsum_per : (r * k : ℝ) * (1 + (5 / 18 : ℝ) * Real.log (((N + 1 : ℕ) : ℝ) / ((B * 2 ^ k + 1 : ℕ) : ℝ))) ≤
      20000 * ((B * 2 ^ k : ℕ) : ℝ) ^ ((5 : ℝ) / 9) * dirichletWeight E ((5 : ℝ) / 9) N := by
    have hper : ∀ b ∈ S, 1 + (5 / 18 : ℝ) * Real.log (((N + 1 : ℕ) : ℝ) / ((B * 2 ^ k + 1 : ℕ) : ℝ)) ≤
          20000 * ((B * 2 ^ k : ℕ) : ℝ) ^ ((5 : ℝ) / 9) * ∑ y ∈ basin b, (y : ℝ) ^ (-((5 : ℝ) / 9)) := fun b hb => by
      have ⟨_, hb_le, hb_bot, hb3, hcb⟩ := hS b hb
      have hlog := log_factor_le_basin_sum (K := 20000) (by decide) hb_bot hb_le hN
        (fun n hn => by simpa [natCount] using aboveMin_macro_tree_card_ge_five_ninths hc_odd hc3 hb_bot hb3 hcb hn)
      rw [show ((20000 : ℕ) : ℝ) = 20000 by norm_num] at hlog
      have hbp : (b : ℝ) ^ ((5 : ℝ) / 9) ≤ ((B * 2 ^ k : ℕ) : ℝ) ^ ((5 : ℝ) / 9) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hb_le) (by norm_num)
      exact hlog.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbp (by norm_num))
        (Finset.sum_nonneg fun _ _ => by positivity))
    calc (r * k : ℝ) * (1 + (5 / 18 : ℝ) * Real.log (((N + 1 : ℕ) : ℝ) / ((B * 2 ^ k + 1 : ℕ) : ℝ)))
        = ∑ _b ∈ S, (1 + (5 / 18 : ℝ) * Real.log (((N + 1 : ℕ) : ℝ) / ((B * 2 ^ k + 1 : ℕ) : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul, hScard]; push_cast; rfl
      _ ≤ 20000 * ((B * 2 ^ k : ℕ) : ℝ) ^ ((5 : ℝ) / 9) * ∑ y ∈ S.biUnion basin, (y : ℝ) ^ (-((5 : ℝ) / 9)) := by
          rw [Finset.sum_biUnion hbasin_disj, Finset.mul_sum]; exact Finset.sum_le_sum hper
      _ ≤ 20000 * ((B * 2 ^ k : ℕ) : ℝ) ^ ((5 : ℝ) / 9) * dirichletWeight E ((5 : ℝ) / 9) N :=
          mul_le_mul_of_nonneg_left (by rw [dirichletWeight_eq_filter_sum]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub_E fun _ _ _ => by positivity) (by positivity)
  set Cσ : ℝ := max (6 : ℝ) (Real.exp (c1Rate τ * (Real.log ((2 ^ (2 * dirichletShellThreshold c τ (5 / 9)) : ℕ) : ℝ)) ^ (τ / 2)))
  have hpt305 := (unconditional_odd_c_dirichlet_density_rate (σ := (5 : ℝ) / 9) hc_odd hc3 hτ0 hτ1 (by norm_num) (by norm_num)).2.2.1 N hN1
  have hdw_ub : dirichletWeight E ((5 : ℝ) / 9) N ≤
      (9 / 4 : ℝ) * Cσ * (N : ℝ) ^ ((4 : ℝ) / 9) * Real.exp (-c1Rate τ * (Real.log (N : ℝ)) ^ (τ / 2)) := by
    have hmul := (div_le_iff₀ (dirichletNorm_pos ((5 : ℝ) / 9) hN1)).mp hpt305
    have hnorm := mul_le_mul_of_nonneg_left (dirichletNorm_five_ninths_le hN1)
      (show 0 ≤ Cσ * Real.exp (-c1Rate τ * (Real.log (N : ℝ)) ^ (τ / 2)) by positivity)
    linarith
  calc (r * k : ℝ) * (1 + (5 / 18 : ℝ) * Real.log (((N + 1 : ℕ) : ℝ) / ((B * 2 ^ k + 1 : ℕ) : ℝ)))
      ≤ 20000 * ((B * 2 ^ k : ℕ) : ℝ) ^ ((5 : ℝ) / 9) *
          ((9 / 4 : ℝ) * Cσ * (N : ℝ) ^ ((4 : ℝ) / 9) * Real.exp (-c1Rate τ * (Real.log (N : ℝ)) ^ (τ / 2))) :=
        hsum_per.trans (mul_le_mul_of_nonneg_left hdw_ub (by positivity))
    _ = 45000 * Cσ * (N : ℝ) ^ ((4 : ℝ) / 9) * ((B * 2 ^ k : ℕ) : ℝ) ^ ((5 : ℝ) / 9) *
          Real.exp (-c1Rate τ * (Real.log (N : ℝ)) ^ (τ / 2)) := by ring

/-! ## 4. Non-Vacuity, Sharpness Foils, & Principal Declaration `#310` -/

/-- Certified non-vacuity and foil witnesses:
    1. `3x + 5`, `b = 23 > 4 * 5`: genuine `3 ∤ b` bottom whose basin diverges at `σ = 1/2` and `5/9`.
    2. `3x + 1`, `b = 3`: non-bottom `3 ∣ b` foil whose minimum basin is empty (`dirichletWeight = 0`).
    3. `3x + 3`, `b = 3`: scaling ideal (`3 ∣ c`) where `dirichletWeight > 3^(-σ)` for `N ≥ 15`. -/
theorem pt310_nonvacuity_and_foil_witnesses :
    (IsSyrBottomC 5 23 ∧ 23 % 3 ≠ 0 ∧ 4 * 5 < 23 ∧
      Filter.Tendsto (fun N : ℕ => dirichletWeight {y : ℕ | y % 2 = 1 ∧ SyrReachesAsMinC 5 23 y} ((1 : ℝ) / 2) N)
        Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun N : ℕ => dirichletWeight {y : ℕ | y % 2 = 1 ∧ SyrReachesAsMinC 5 23 y} ((5 : ℝ) / 9) N)
        Filter.atTop Filter.atTop) ∧
    (¬ IsSyrBottomC 1 3 ∧
      ∀ σ : ℝ, ∀ N : ℕ, dirichletWeight {y : ℕ | y % 2 = 1 ∧ SyrReachesAsMinC 1 3 y} σ N = 0) ∧
    (IsSyrBottomC 3 3 ∧
      ∀ σ : ℝ, ∀ N : ℕ, 15 ≤ N →
        (3 : ℝ) ^ (-σ) < dirichletWeight {y : ℕ | y % 2 = 1 ∧ SyrReachesAsMinC 3 3 y} σ N) := by
  have ⟨_, hb23, h23nd, h23gt⟩ := pt309_nonvacuity_and_exponent_separation
  have ht_half := odd_c_basin_dirichletWeight_tendsto_atTop_of_le_five_ninths (c := 5) (b := 23) (σ := (1 : ℝ) / 2) (by decide) (by decide) hb23 h23nd (by decide) (by norm_num) (by norm_num)
  have ht_59 := odd_c_basin_dirichletWeight_tendsto_atTop_of_le_five_ninths (c := 5) (b := 23) (σ := (5 : ℝ) / 9) (by decide) (by decide) hb23 h23nd (by decide) (by norm_num) (by norm_num)
  have h5_step : syrOddStepC 1 5 = 1 := by
    unfold syrOddStepC
    have hv : v2 16 = 4 := by rw [show (16 : ℕ) = 2 * (2 * (2 * (2 * 1))) by norm_num]; repeat rw [v2_two_mul (by omega)]; simp [v2]
    simp [hv]
  have hno_1_3 : ∀ y : ℕ, 1 ≤ y → ¬ SyrReachesAsMinC 1 3 y := fun y hy ⟨⟨j, hj⟩, hmin⟩ => by
    cases j with
    | zero =>
      dsimp only [Function.iterate_zero, id] at hj; subst hj
      have h3 : syrOddStepC 1 3 = 5 := by
        unfold syrOddStepC
        have hv : v2 10 = 1 := by rw [show (10 : ℕ) = 2 * 5 by norm_num, v2_two_mul (by omega)]; simp [v2]
        simp [hv]
      have he : (syrOddStepC 1)^[2] 3 = 1 := by show syrOddStepC 1 (syrOddStepC 1 3) = 1; rw [h3, h5_step]
      have := hmin 2; rw [he] at this; omega
    | succ j' =>
      rw [Function.iterate_succ_apply'] at hj
      exact syrOddStepC_not_dvd_three (c := 1) (by decide) (syrOddStepC_iterate_pos hy j') (by rw [hj])
  have hdw_1_3 : ∀ σ : ℝ, ∀ N : ℕ, dirichletWeight {y : ℕ | y % 2 = 1 ∧ SyrReachesAsMinC 1 3 y} σ N = 0 := fun σ N => by
    unfold dirichletWeight; refine Finset.sum_eq_zero fun y hy => ?_; simp [hno_1_3 y (Finset.mem_Ico.mp hy).1]
  have ⟨_, hbot3, _⟩ := three_x_plus_3_div3_scaling_shows_coprime3_necessary
  have hdw_3_3 : ∀ σ : ℝ, ∀ N : ℕ, 15 ≤ N → (3 : ℝ) ^ (-σ) < dirichletWeight {y : ℕ | y % 2 = 1 ∧ SyrReachesAsMinC 3 3 y} σ N := fun σ N hN => by
    let S3 : Set ℕ := {y : ℕ | y % 2 = 1 ∧ SyrReachesAsMinC 3 3 y}
    have h3m : (3 : ℕ) ∈ S3 := ⟨by decide, ⟨⟨0, rfl⟩, hbot3.2.2⟩⟩
    have h15 : syrOddStepC 3 15 = 3 := by rw [three_x_plus_3_div3_scaling_shows_coprime3_necessary.1 5, h5_step]
    have h15m : (15 : ℕ) ∈ S3 := ⟨by decide, ⟨⟨1, by simpa using h15⟩, fun j => by
      cases j with | zero => decide | succ j => rw [Function.iterate_succ_apply, h15]; exact hbot3.2.2 j⟩⟩
    have hsub : ({3, 15} : Finset ℕ) ⊆ (Finset.Ico 1 (N + 1)).filter (· ∈ S3) := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by assumption⟩
    have hsum : (3 : ℝ) ^ (-σ) + (15 : ℝ) ^ (-σ) ≤ dirichletWeight S3 σ N := by
      rw [dirichletWeight_eq_filter_sum]
      calc (3 : ℝ) ^ (-σ) + (15 : ℝ) ^ (-σ) = ∑ n ∈ ({3, 15} : Finset ℕ), (n : ℝ) ^ (-σ) := by simp
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by simpa using hsub hx) fun _ _ _ => by positivity
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 15) (-σ)]
  exact ⟨⟨hb23, h23nd, h23gt, ht_half, ht_59⟩, ⟨fun hb => hno_1_3 3 (by decide) ⟨⟨0, rfl⟩, hb.2.2⟩, hdw_1_3⟩, ⟨hbot3, hdw_3_3⟩⟩

/-- **Principal Declaration `#310` (`odd_c_five_ninths_dirichlet_and_escape_bridge_core`):**
    Zero-`PT #298` unconditional closure bundling:
    1. Critical (`σ = α`) and subcritical (`0 < σ < α ≤ 1`) finite-`N` Abel summation bounds;
    2. Unconditional basin Dirichlet divergence for all `0 ≤ σ ≤ 5/9` (breaking `σ = 1/2`);
    3. Sharp `3 ∣ b` finite-sum vs divergence dichotomy (`3 ∤ c`);
    4. Scale-invariant drop-ratio multi-orbit escape cap (`σ = 5/9`);
    5. `PT #305` sharpened escape cap above `exp((log N)^τ)` (`45000 = 20000 * 9/4`);
    6. `3x + 5` (`b = 23`), `3x + 1` (`b = 3` non-bottom), and `3x + 3` (`b = 3` ideal)
       witnesses (`collatz_conjecture_closed = false`). -/
theorem odd_c_five_ninths_dirichlet_and_escape_bridge_core :
    (∀ {S : Set ℕ} {α c₀ : ℝ} {N₀ N : ℕ}, 0 < α → α ≤ 1 → 0 ≤ c₀ → 1 ≤ N₀ → N₀ ≤ N →
      (∀ n, N₀ ≤ n → n ≤ N → c₀ * (n : ℝ) ^ α ≤ (natCount S n : ℝ)) →
      c₀ * (1 + (α / 2) * Real.log (((N + 1 : ℕ) : ℝ) / ((N₀ + 1 : ℕ) : ℝ))) ≤ dirichletWeight S α N) ∧
    (∀ {S : Set ℕ} {α σ c₀ : ℝ} {N₀ N : ℕ}, 0 < α → α ≤ 1 → 0 < σ → σ < α → 0 ≤ c₀ → 1 ≤ N₀ → N₀ ≤ N →
      (∀ n, N₀ ≤ n → n ≤ N → c₀ * (n : ℝ) ^ α ≤ (natCount S n : ℝ)) →
      c₀ * ((N : ℝ) ^ (α - σ) + (σ / (2 * (α - σ))) * (((N + 1 : ℕ) : ℝ) ^ (α - σ) - ((N₀ + 1 : ℕ) : ℝ) ^ (α - σ))) ≤ dirichletWeight S σ N) ∧
    (∀ {c b : ℕ} {σ : ℝ}, c % 2 = 1 → c % 3 ≠ 0 → IsSyrBottomC c b → b % 3 ≠ 0 → c ≤ b → 0 ≤ σ → σ ≤ (5 : ℝ) / 9 →
      Filter.Tendsto (fun N : ℕ => dirichletWeight {y : ℕ | y % 2 = 1 ∧ SyrReachesAsMinC c b y} σ N) Filter.atTop Filter.atTop) ∧
    (∀ {c b : ℕ} {σ : ℝ}, c % 2 = 1 → c % 3 ≠ 0 → IsSyrBottomC c b → 0 ≤ σ → σ ≤ (5 : ℝ) / 9 →
      (3 ∣ b → ∀ N : ℕ, b ≤ N → dirichletWeight {y : ℕ | y % 2 = 1 ∧ SyrReachesAsMinC c b y} σ N = (b : ℝ) ^ (-σ)) ∧
      (b % 3 ≠ 0 → c ≤ b → Filter.Tendsto (fun N : ℕ => dirichletWeight {y : ℕ | y % 2 = 1 ∧ SyrReachesAsMinC c b y} σ N) Filter.atTop Filter.atTop)) ∧
    (∀ {c r B k N T : ℕ}, c % 2 = 1 → c % 3 ≠ 0 → ∀ xs : Fin r → ℕ,
      (∀ i, xs i % 2 = 1) → (∀ i, 1 ≤ xs i) → (∀ i, max (xs i) c ≤ B) →
      (∀ i s t, (syrOddStepC c)^[s] (xs i) = (syrOddStepC c)^[t] (xs i) → s = t) →
      (∀ i j, i ≠ j → ∀ s t, (syrOddStepC c)^[s] (xs i) ≠ (syrOddStepC c)^[t] (xs j)) → B * 2 ^ k ≤ N →
      (r * k : ℝ) * (1 + (5 / 18 : ℝ) * Real.log (((N + 1 : ℕ) : ℝ) / ((B * 2 ^ k + 1 : ℕ) : ℝ))) ≤
        20000 * ∑ y ∈ Finset.Ico 1 (N + 1), ((finiteOrbitMinC c T y : ℕ) : ℝ) ^ ((5 : ℝ) / 9) / (y : ℝ) ^ ((5 : ℝ) / 9)) ∧
    (∀ {c r B k N : ℕ} {τ : ℝ}, c % 2 = 1 → c % 3 ≠ 0 → 0 < τ → τ < 1 →
      Real.exp ((Real.log (N : ℝ)) ^ τ) ≤ (B : ℝ) → ∀ xs : Fin r → ℕ,
      (∀ i, xs i % 2 = 1) → (∀ i, 1 ≤ xs i) → (∀ i, max (xs i) c ≤ B) →
      (∀ i s t, (syrOddStepC c)^[s] (xs i) = (syrOddStepC c)^[t] (xs i) → s = t) →
      (∀ i j, i ≠ j → ∀ s t, (syrOddStepC c)^[s] (xs i) ≠ (syrOddStepC c)^[t] (xs j)) → B * 2 ^ k ≤ N →
      (r * k : ℝ) * (1 + (5 / 18 : ℝ) * Real.log (((N + 1 : ℕ) : ℝ) / ((B * 2 ^ k + 1 : ℕ) : ℝ))) ≤
        45000 * max (6 : ℝ) (Real.exp (c1Rate τ * (Real.log ((2 ^ (2 * dirichletShellThreshold c τ (5 / 9)) : ℕ) : ℝ)) ^ (τ / 2))) *
          (N : ℝ) ^ ((4 : ℝ) / 9) * ((B * 2 ^ k : ℕ) : ℝ) ^ ((5 : ℝ) / 9) * Real.exp (-c1Rate τ * (Real.log (N : ℝ)) ^ (τ / 2))) ∧
    ((IsSyrBottomC 5 23 ∧ 23 % 3 ≠ 0 ∧ 4 * 5 < 23 ∧
        Filter.Tendsto (fun N : ℕ => dirichletWeight {y : ℕ | y % 2 = 1 ∧ SyrReachesAsMinC 5 23 y} ((1 : ℝ) / 2) N) Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun N : ℕ => dirichletWeight {y : ℕ | y % 2 = 1 ∧ SyrReachesAsMinC 5 23 y} ((5 : ℝ) / 9) N) Filter.atTop Filter.atTop) ∧
      (¬ IsSyrBottomC 1 3 ∧ ∀ σ : ℝ, ∀ N : ℕ, dirichletWeight {y : ℕ | y % 2 = 1 ∧ SyrReachesAsMinC 1 3 y} σ N = 0) ∧
      (IsSyrBottomC 3 3 ∧ ∀ σ : ℝ, ∀ N : ℕ, 15 ≤ N → (3 : ℝ) ^ (-σ) < dirichletWeight {y : ℕ | y % 2 = 1 ∧ SyrReachesAsMinC 3 3 y} σ N)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun hα0 hα1 hc0 hN₀ hN hlb => dirichletWeight_ge_of_pow_count_critical hα0 hα1 hc0 hN₀ hN hlb,
   fun hα0 hα1 hσ0 hσα hc0 hN₀ hN hlb => dirichletWeight_ge_of_pow_count_subcritical hα0 hα1 hσ0 hσα hc0 hN₀ hN hlb,
   fun hc hc3 hb hb3 hcb hσ0 hσ => odd_c_basin_dirichletWeight_tendsto_atTop_of_le_five_ninths hc hc3 hb hb3 hcb hσ0 hσ,
   fun hc hc3 hb hσ0 hσ => odd_c_basin_dirichlet_dichotomy_div3 hc hc3 hb hσ0 hσ,
   fun hc hc3 xs ho hp hb hi hd hN => odd_c_drop_ratio_five_ninths_multi_orbit_cap hc hc3 xs ho hp hb hi hd hN,
   fun hc hc3 hτ0 hτ1 hBf xs ho hp hb hi hd hN => odd_c_pt305_sharpened_escape_count_cap hc hc3 hτ0 hτ1 hBf xs ho hp hb hi hd hN,
   pt310_nonvacuity_and_foil_witnesses,
   ⟨false, rfl⟩⟩

end PostTaoBridge.OddCFiveNinthsDirichletAndEscapeBridgeCore

/- APAF Bioinformatics | OddCFiveNinthsDirichletAndEscapeBridgeCore.lean | Approved | 2026-12-28 -/
