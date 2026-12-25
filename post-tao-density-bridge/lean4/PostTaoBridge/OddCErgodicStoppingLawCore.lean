/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.ErgodicStoppingWindowCore
import PostTaoBridge.ExactErgodicStoppingTimeLaw
import PostTaoBridge.OddCQuasiPolylogAndLinearStoppingCore

/-!
# Odd-`c` Sharp Ergodic Stopping-Time Law (`2 / (2 - log₂ 3) + ε`) & Finite-`N` Rates (`#238`)

Extends `ErgodicStoppingWindowCore` and `ExactErgodicStoppingTimeLaw` unconditionally to every odd
`c ≥ 1` with `3 ∤ c`:
1. **`ergodicWinBadC` & `ergodicWinBadC_card_bound`:** zero-duplication cylinder-event transfer
   from `ergodicWinBad_card_bound` via `#233`'s `oddDyadicShell_syrHalvingTupleC_pred_not_card_eq`
   and `syrHalvingTupleC_take`.
2. **`odd_ergodic_stopping_hierarchy_odd_c`:** `r`-level odd-shell bound for arbitrary step budget
   `t ≤ ⌊α * m⌋` under `16 ≤ M`, `4096 * M ^ 2 ≤ m_min ≤ m₀`, and `16 * c ≤ 2 ^ (m₀ / 32)`.
3. **`unconditional_odd_c_exact_ergodic_stopping_upper_bound`:** for every `ε > 0`, produces a
   **`c`-independent** `C_ε > 0` such that for every odd `c ≥ 1` with `3 ∤ c`, almost all `n`
   drop below `exp (C_ε * (log (log n)) ^ 2)` within `⌊(2 / (2 - log₂ 3) + ε) * Nat.log 2 n⌋₊`
   steps, with explicit finite-`N` natural-density bound `≤ 3 * 2 ^ (-((Nat.log 2 (Nat.log 2 N)) ^ 2))`.
4. **Principal Declaration `#238`:** `odd_c_exact_ergodic_stopping_law_and_finite_N_rate_core`
   (`0` axioms; `collatz_conjecture_closed = false`).
-/

namespace PostTaoBridge.OddCErgodicStoppingLawCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.FixedFloorCheckpointHierarchy
open PostTaoBridge.QuasiPolylogCheckpointRelay
open PostTaoBridge.QuantitativeErgodicNaturalDensityRateCore
open PostTaoBridge.ErgodicStoppingWindowCore
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCMultiLegCoalescenceCore
open PostTaoBridge.OddCWindowedSuffixCheckpointCore
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCQuasiPolylogAndLinearStoppingCore

/-! ## 1. Zero-Duplication Transfer of `ergodicWinBad` to Odd `c` -/

/-- Odd-`c` parameterised bad checkpoint window on `oddDyadicShell (m + 1)`. -/
noncomputable def ergodicWinBadC (c M m : ℕ) : Finset ℕ :=
  let t := 10 * (m / 22); let t₀ := t - 8 * (m / 512)
  (oddDyadicShell (m + 1)).filter (fun u => ¬ (
    (∀ s ∈ Finset.Icc t₀ t,
      2 * s - (s / M + 1) ≤ (syrHalvingTupleC c s u).sum ∧
      (syrHalvingTupleC c s u).sum ≤ 2 * s + (s / M + 1)) ∧
    (∃ s ∈ Finset.Icc t₀ t,
      syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum)))

lemma mem_ergodicWinBadC_iff {c M m u : ℕ} :
    u ∈ ergodicWinBadC c M m ↔ u ∈ oddDyadicShell (m + 1) ∧
      ¬ ((∀ s ∈ Finset.Icc (10 * (m / 22) - 8 * (m / 512)) (10 * (m / 22)),
          2 * s - (s / M + 1) ≤ (syrHalvingTupleC c s u).sum ∧
          (syrHalvingTupleC c s u).sum ≤ 2 * s + (s / M + 1)) ∧
        (∃ s ∈ Finset.Icc (10 * (m / 22) - 8 * (m / 512)) (10 * (m / 22)),
          syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum)) := by
  unfold ergodicWinBadC; simp [Finset.mem_filter]

/-- Exact cardinality invariance `|ergodicWinBadC c M m| = |ergodicWinBad M m|` for all odd `c`. -/
theorem ergodicWinBadC_card_eq {c M m : ℕ} (hc_odd : c % 2 = 1) (hM : 16 ≤ M)
    (hm : 4096 * M ^ 2 ≤ m) :
    (ergodicWinBadC c M m).card = (ergodicWinBad M m).card := by
  have hM2 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hm_ge : 4096 ≤ m := by nlinarith
  let t := 10 * (m / 22); let t₀ := t - 8 * (m / 512)
  let S := oddDyadicShell (m + 1)
  let P : List ℕ → Prop := fun ks =>
    (∀ s ∈ Finset.Icc t₀ t,
      2 * s - (s / M + 1) ≤ (ks.take s).sum ∧ (ks.take s).sum ≤ 2 * s + (s / M + 1)) ∧
    (∃ s ∈ Finset.Icc t₀ t, syracuseTupleC (ks.take s) < 16 * 2 ^ (ks.take s).sum)
  have hsupp : ∀ ks : List ℕ, ks.length = t → (∀ a ∈ ks, 1 ≤ a) → P ks → ks.sum ≤ m - 1 := by
    intro ks hlen _ hP
    have ht_in : t ∈ Finset.Icc t₀ t := Finset.mem_Icc.mpr ⟨by dsimp [t₀, t]; omega, le_rfl⟩
    have hhi := (hP.1 t ht_in).2
    rw [List.take_of_length_le (by rw [hlen])] at hhi
    have ht_divM : t / M ≤ t / 16 := Nat.div_le_div_left hM (by decide)
    have hbd : 2 * t + (t / 16 + 1) ≤ m - 1 := by dsimp [t]; omega
    exact le_trans hhi (by omega)
  have heq_c : ergodicWinBadC c M m = S.filter (fun u => ¬ P (syrHalvingTupleC c t u)) := by
    ext u
    simp only [mem_ergodicWinBadC_iff, Finset.mem_filter, P, S]
    refine and_congr_right fun _ => not_congr ?_
    refine and_congr (forall₂_congr fun s hs => ?_) (exists_congr fun s => and_congr_right fun hs => ?_)
    · rw [syrHalvingTupleC_take c t s u (Finset.mem_Icc.mp hs).2]
    · rw [syrHalvingTupleC_take c t s u (Finset.mem_Icc.mp hs).2]
  have heq_1 : ergodicWinBad M m = S.filter (fun u => ¬ P (syrHalvingTuple t u)) := by
    ext u
    simp only [mem_ergodicWinBad_iff, Finset.mem_filter, P, S]
    refine and_congr_right fun _ => not_congr ?_
    refine and_congr (forall₂_congr fun s hs => ?_) (exists_congr fun s => and_congr_right fun hs => ?_)
    · rw [syrHalvingTuple_take t s u (Finset.mem_Icc.mp hs).2]
    · rw [syrHalvingTuple_take t s u (Finset.mem_Icc.mp hs).2]
  rw [heq_c, heq_1]
  convert oddDyadicShell_syrHalvingTupleC_pred_not_card_eq (j := t) hc_odd (by omega) P hsupp

/-- Odd-`c` bad-window exponential tail transferred verbatim from `ergodicWinBad_card_bound`. -/
theorem ergodicWinBadC_card_bound {c M m : ℕ} (hc_odd : c % 2 = 1) (hM : 16 ≤ M)
    (hm : 4096 * M ^ 2 ≤ m) :
    ((ergodicWinBadC c M m).card : ℝ) ≤
      ((2 * m ^ 2 + 40 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ)) := by
  rw [ergodicWinBadC_card_eq hc_odd hM hm]
  exact ergodicWinBad_card_bound M m hM hm

/-! ## 2. Odd-`c` Parameterised Ergodic Stopping-Time Hierarchy -/

private lemma erg_odd_stop_empty_below_odd_c (c : ℕ) (α : ℝ) (m₀ k : ℕ) (hkm : k < m₀) :
    (oddDyadicShell (k + 1)).filter (fun u : ℕ =>
      ∀ t ≤ Nat.floor (α * (k : ℝ)), 2 ^ m₀ < Nat.iterate (collatzShortcutC c) t u) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
  rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel] at hu
  have h0 := hu.2 0 (Nat.zero_le _); rw [Function.iterate_zero_apply] at h0
  have hu_lt : u < 2 ^ m₀ := lt_of_lt_of_le hu.1.1.2 (Nat.pow_le_pow_right (by decide) (by omega))
  omega

private lemma erg_slice_stop_fixed_floor_card_bound_odd_c {c : ℕ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (α : ℝ) (M m₀ m s S_val k_tgt : ℕ)
    (P : ℝ) (hP_ge1 : 1 ≤ P) (hM : 16 ≤ M) (hm : 4096 * M ^ 2 ≤ m)
    (hc_m : 16 * c ≤ 2 ^ (m / 32))
    (hs_lo : 10 * (m / 22) - 8 * (m / 512) ≤ s) (hs_hi : s ≤ 10 * (m / 22))
    (hS_lo : 2 * s - (s / M + 1) ≤ S_val) (hS_hi : S_val ≤ 2 * s + (s / M + 1))
    (hk_eq : k_tgt = Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val))
    (hstep : ∀ d : ℕ, d ≤ 2 →
      S_val + Nat.floor (α * ((k_tgt + d : ℕ) : ℝ)) ≤ Nat.floor (α * (m : ℝ)))
    (hy_bd : ∀ d : ℕ, d ≤ 2 →
      (((oddDyadicShell (k_tgt + d + 1)).filter (fun y : ℕ =>
          ∀ t₂ ≤ Nat.floor (α * ((k_tgt + d : ℕ) : ℝ)),
            2 ^ m₀ < Nat.iterate (collatzShortcutC c) t₂ y)).card : ℝ) ≤
        P * (2 : ℝ) ^ (k_tgt + d) * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ))) :
    (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
        (syrHalvingTupleC c s u).sum = S_val ∧
        syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ S_val ∧
        ∀ t ≤ Nat.floor (α * (m : ℝ)), 2 ^ m₀ < Nat.iterate (collatzShortcutC c) t u)).card : ℝ) ≤
      119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) := by
  have _hP := hP_ge1
  have hM2 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hm4096 : 4096 ≤ m := by nlinarith
  have hm16 : s / M ≤ s / 16 := Nat.div_le_div_left hM (by decide)
  have hdrop := checkpoint_drop_and_window_odd_c hc_odd m s S_val hm4096 hc_m hs_lo hs_hi (by omega) (by omega)
  dsimp only at hdrop; rw [← hk_eq] at hdrop
  rcases hdrop with ⟨_, _, _, hk2S_le, hy_sh⟩
  let S_slice := (oddDyadicShell (m + 1)).filter (fun u =>
    (syrHalvingTupleC c s u).sum = S_val ∧ syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ S_val)
  let E_y : ℕ → Finset ℕ := fun k => (oddDyadicShell (k + 1)).filter (fun y : ℕ =>
    ∀ t₂ ≤ Nat.floor (α * (k : ℝ)), 2 ^ m₀ < Nat.iterate (collatzShortcutC c) t₂ y)
  let Y_bad : Finset ℕ := E_y k_tgt ∪ E_y (k_tgt + 1) ∪ E_y (k_tgt + 2)
  let M_cap := (16 * 2 ^ S_val) / 3 ^ s + 1
  have hS_pos : ∀ u ∈ S_slice, 1 ≤ u := by
    intro u hu; rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu
    exact le_trans (Nat.one_le_pow _ _ (by decide)) hu.1.1.1
  have hS_lt : ∀ u ∈ S_slice, syracuseTupleC (syrHalvingTupleC c s u) < M_cap * 3 ^ s := by
    intro u hu; have h1 := (Finset.mem_filter.mp hu).2.2
    have hdm := Nat.div_add_mod' (16 * 2 ^ S_val) (3 ^ s)
    have hmod := Nat.mod_lt (16 * 2 ^ S_val) (by positivity : 0 < 3 ^ s)
    dsimp only [M_cap]; rw [Nat.add_mul, one_mul]; omega
  have hfib := (syracuse_pointwise_fiber_bound_odd_c_sharp hc3 S_slice Y_bad s S_val M_cap
    (Nat.succ_le_succ (Nat.zero_le _)) hS_pos (fun u hu => (Finset.mem_filter.mp hu).2.1) hS_lt).2
  have hsub : (oddDyadicShell (m + 1)).filter (fun u =>
      (syrHalvingTupleC c s u).sum = S_val ∧
      syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ S_val ∧
      ∀ t ≤ Nat.floor (α * (m : ℝ)), 2 ^ m₀ < Nat.iterate (collatzShortcutC c) t u) ⊆
      S_slice.filter (fun u => Nat.iterate (syrOddStepC c) s u ∈ Y_bad) := by
    intro u hu; rw [Finset.mem_filter] at hu ⊢
    rcases hu with ⟨hu_sh, hsum_u, hC_u, hstop_u⟩
    refine ⟨Finset.mem_filter.mpr ⟨hu_sh, hsum_u, hC_u⟩, ?_⟩
    have hu_mem := hu_sh; rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu_mem
    have hu_pos : 1 ≤ u := le_trans (Nat.one_le_pow _ _ (by decide)) hu_mem.1.1
    have hiter_S : Nat.iterate (collatzShortcutC c) S_val u = Nat.iterate (syrOddStepC c) s u := by
      rw [← hsum_u]; exact iterate_collatzShortcutC_halvingTupleC_sum hc_odd s u hu_pos hu_mem.2
    have hy_not_le : ∀ d : ℕ, d ≤ 2 →
        ∀ t₂ ≤ Nat.floor (α * ((k_tgt + d : ℕ) : ℝ)),
          2 ^ m₀ < Nat.iterate (collatzShortcutC c) t₂ (Nat.iterate (syrOddStepC c) s u) := by
      intro d hd t₂ ht₂
      have hst := hstop_u (t₂ + S_val) (le_trans (by omega) (hstep d hd))
      rwa [Function.iterate_add_apply, hiter_S] at hst
    rcases hy_sh u hu_sh hsum_u hC_u |> fun h => by
        rw [Finset.mem_union, Finset.mem_union] at h; exact h with (hy1 | hy2) | hy3
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hy1, hy_not_le 0 (by decide)⟩))))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hy2, hy_not_le 1 (by decide)⟩))))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hy3, hy_not_le 2 (by decide)⟩))
  have hM_3s : M_cap * 3 ^ s ≤ 17 * 2 ^ S_val := by
    have hdiv_le := Nat.div_mul_le_self (16 * 2 ^ S_val) (3 ^ s)
    dsimp only [M_cap]; rw [Nat.add_mul, one_mul]; omega
  have hM_2k : M_cap * 2 ^ k_tgt ≤ 17 * 2 ^ m := by
    have hstep_nat : (3 ^ s * 2 ^ S_val) * (M_cap * 2 ^ k_tgt) ≤ (3 ^ s * 2 ^ S_val) * (17 * 2 ^ m) :=
      calc (3 ^ s * 2 ^ S_val) * (M_cap * 2 ^ k_tgt) = (M_cap * 3 ^ s) * (2 ^ k_tgt * 2 ^ S_val) := by ring
        _ ≤ (17 * 2 ^ S_val) * (3 ^ s * 2 ^ m) := Nat.mul_le_mul hM_3s hk2S_le
        _ = (3 ^ s * 2 ^ S_val) * (17 * 2 ^ m) := by ring
    exact Nat.le_of_mul_le_mul_left hstep_nat (by positivity)
  have hY_bd : (Y_bad.card : ℝ) ≤
      7 * P * (2 : ℝ) ^ k_tgt * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) := by
    have hR : (Y_bad.card : ℝ) ≤
        ((E_y k_tgt).card : ℝ) + ((E_y (k_tgt + 1)).card : ℝ) + ((E_y (k_tgt + 2)).card : ℝ) := by
      exact_mod_cast (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have h0 := hy_bd 0 (by decide)
    have h1 := hy_bd 1 (by decide)
    have h2 := hy_bd 2 (by decide)
    rw [pow_add, show (2 : ℝ) ^ 1 = 2 by norm_num] at h1
    rw [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num] at h2
    simp only [Nat.add_zero] at h0
    linarith
  have hcard_R : (((oddDyadicShell (m + 1)).filter (fun u =>
      (syrHalvingTupleC c s u).sum = S_val ∧ syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ S_val ∧
      ∀ t ≤ Nat.floor (α * (m : ℝ)), 2 ^ m₀ < Nat.iterate (collatzShortcutC c) t u)).card : ℝ) ≤
      (M_cap : ℝ) * (Y_bad.card : ℝ) := by exact_mod_cast (Finset.card_le_card hsub).trans hfib
  have hM2k_R : (M_cap : ℝ) * (2 : ℝ) ^ k_tgt ≤ 17 * (2 : ℝ) ^ m := by exact_mod_cast hM_2k
  calc _ ≤ (M_cap : ℝ) * (Y_bad.card : ℝ) := hcard_R
    _ ≤ (M_cap : ℝ) * (7 * P * (2 : ℝ) ^ k_tgt * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hY_bd (Nat.cast_nonneg _)
    _ = 7 * P * ((M_cap : ℝ) * (2 : ℝ) ^ k_tgt) * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) := by ring
    _ ≤ 7 * P * (17 * (2 : ℝ) ^ m) * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM2k_R (by positivity)) (by positivity)
    _ = 119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) := by ring

/-- Odd-`c` parameterised ergodic stopping-time `r`-induction hierarchy. -/
theorem odd_ergodic_stopping_hierarchy_odd_c {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (α : ℝ) (M m_min : ℕ) (hM : 16 ≤ M) (hm_min : 4096 * M ^ 2 ≤ m_min)
    (hstep_budget : ∀ m : ℕ, m_min ≤ m →
      ∀ s ∈ Finset.Icc (10 * (m / 22) - 8 * (m / 512)) (10 * (m / 22)),
      ∀ S_val ∈ Finset.Icc (2 * s - (s / M + 1)) (2 * s + (s / M + 1)),
      ∀ d : ℕ, d ≤ 2 →
        10 * (Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val) + 3) ≤ 9 * m ∧
        S_val + Nat.floor (α * ((Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val) + d : ℕ) : ℝ)) ≤
          Nat.floor (α * (m : ℝ))) :
    ∀ (r K m₀ m : ℕ), m_min ≤ m₀ → 16 * c ≤ 2 ^ (m₀ / 32) → m ≤ K →
      9 ^ (r + 1) * m ≤ 10 ^ (r + 1) * m₀ →
      (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
          ∀ t ≤ Nat.floor (α * (m : ℝ)), 2 ^ m₀ < Nat.iterate (collatzShortcutC c) t u)).card : ℝ) ≤
        ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1) *
          (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) := by
  intro r
  induction r with
  | zero =>
    intro K m₀ m hm₀ hc_m0 hmK hguard
    by_cases hm_lt : m < m₀
    · rw [erg_odd_stop_empty_below_odd_c c α m₀ m hm_lt, Finset.card_empty, Nat.cast_zero]; positivity
    · have hm_ge_min : m_min ≤ m := le_trans hm₀ (Nat.not_lt.mp hm_lt)
      have hm_4096M : 4096 * M ^ 2 ≤ m := le_trans hm_min hm_ge_min
      have hM2 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ (by omega)
      have hm_ge : 4096 ≤ m := by nlinarith
      have hc_m : 16 * c ≤ 2 ^ (m / 32) :=
        hc_m0.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (Nat.not_lt.mp hm_lt)))
      have hguard0 : 9 * m ≤ 10 * m₀ := by simpa using hguard
      have hpart : (oddDyadicShell (m + 1)).filter (fun u : ℕ =>
            ∀ t_s ≤ Nat.floor (α * (m : ℝ)), 2 ^ m₀ < Nat.iterate (collatzShortcutC c) t_s u) ⊆
          ergodicWinBadC c M m := by
        intro u hu; rw [Finset.mem_filter] at hu; rw [mem_ergodicWinBadC_iff]
        refine ⟨hu.1, fun ⟨hsum_all, s, hs, hC_lt⟩ => ?_⟩
        rw [Finset.mem_Icc] at hs
        have hs_S := hsum_all s (Finset.mem_Icc.mpr hs)
        have hk_b := hstep_budget m hm_ge_min s (Finset.mem_Icc.mpr hs) _ (Finset.mem_Icc.mpr hs_S) 2 le_rfl
        have hk_lt_m0 : Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ (syrHalvingTupleC c s u).sum) + 2 < m₀ := by omega
        have hm16 : s / M ≤ s / 16 := Nat.div_le_div_left hM (by decide)
        have hdrop := checkpoint_drop_and_window_odd_c hc_odd m s (syrHalvingTupleC c s u).sum hm_ge hc_m
          hs.1 hs.2 (by omega) (by omega)
        have hy_sh := hdrop.2.2.2.2 u hu.1 rfl hC_lt
        have hu_mem := hu.1; rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu_mem
        have hu_pos : 1 ≤ u := le_trans (Nat.one_le_pow _ _ (by decide)) hu_mem.1.1
        have hstop_s := hu.2 (syrHalvingTupleC c s u).sum (le_trans (Nat.le_add_right _ _) hk_b.2)
        rw [iterate_collatzShortcutC_halvingTupleC_sum hc_odd s u hu_pos hu_mem.2] at hstop_s
        have hy_lt : Nat.iterate (syrOddStepC c) s u < 2 ^ m₀ := by
          rw [Finset.mem_union, Finset.mem_union] at hy_sh
          rcases hy_sh with (h1 | h2) | h3
          · rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at h1
            exact lt_of_lt_of_le h1.1.2 (Nat.pow_le_pow_right (by decide) (by omega))
          · rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at h2
            exact lt_of_lt_of_le h2.1.2 (Nat.pow_le_pow_right (by decide) (by omega))
          · rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at h3
            exact lt_of_lt_of_le h3.1.2 (Nat.pow_le_pow_right (by decide) (by omega))
        omega
      have hcard_R := (Nat.cast_le.mpr (Finset.card_le_card hpart)).trans
        (ergodicWinBadC_card_bound hc_odd hM hm_4096M)
      have h2m40 : ((2 * m ^ 2 + 40 : ℕ) : ℝ) ≤ ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ 1 := by
        have hmK2 : m ^ 2 ≤ (K + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hK1 : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow 2 (K + 1) (by omega)
        have hnat : 2 * m ^ 2 + 40 ≤ 2 ^ 15 * (K + 1) ^ 2 :=
          calc 2 * m ^ 2 + 40 ≤ 2 * (K + 1) ^ 2 + 40 * (K + 1) ^ 2 :=
                Nat.add_le_add (Nat.mul_le_mul_left 2 hmK2) (by simpa using Nat.mul_le_mul_left 40 hK1)
            _ = 42 * (K + 1) ^ 2 := by ring
            _ ≤ 2 ^ 15 * (K + 1) ^ 2 := Nat.mul_le_mul_right _ (by decide)
        exact (Nat.cast_le.mpr hnat).trans_eq (by simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_one])
      have hexp_le : (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hm0_le_m : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.not_lt.mp hm_lt
        have h256 : ((256 * M ^ 2 : ℕ) : ℝ) = 2 * ((128 * M ^ 2 : ℕ) : ℝ) := by
          rw [show 256 * M ^ 2 = 2 * (128 * M ^ 2) by ring, Nat.cast_mul]; norm_num
        have hm_nn : 0 ≤ (m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ) := by positivity
        have hm_div2 : (m₀ : ℝ) / (2 * ((128 * M ^ 2 : ℕ) : ℝ)) ≤
            (m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ) :=
          le_trans (div_le_div_of_nonneg_right hm0_le_m (by positivity))
            (by rw [show (m : ℝ) / (2 * ((128 * M ^ 2 : ℕ) : ℝ)) =
                  ((m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ)) / 2 by ring]; linarith)
        rw [h256, neg_div, neg_div]; linarith [hm_div2]
      calc _ ≤ ((2 * m ^ 2 + 40 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ)) := hcard_R
        _ ≤ ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ 1 * (2 : ℝ) ^ m *
              (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h2m40 (by positivity)) hexp_le (by positivity) (by positivity)
  | succ r ih =>
    intro K m₀ m hm₀ hc_m0 hmK hguard
    by_cases hm_lt : m < m₀
    · rw [erg_odd_stop_empty_below_odd_c c α m₀ m hm_lt, Finset.card_empty, Nat.cast_zero]; positivity
    · have hm_ge_min : m_min ≤ m := le_trans hm₀ (Nat.not_lt.mp hm_lt)
      have hm_4096M : 4096 * M ^ 2 ≤ m := le_trans hm_min hm_ge_min
      have hM2 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ (by omega)
      have hc_m : 16 * c ≤ 2 ^ (m / 32) :=
        hc_m0.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (Nat.not_lt.mp hm_lt)))
      let P : ℝ := ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1)
      have hP_ge1 : 1 ≤ P := one_le_pow₀ (by
        have : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K + 1)
        nlinarith [show (1 : ℝ) ≤ (2 ^ 15 : ℝ) by norm_num])
      let q := m / 22; let t := 10 * q; let w := m / 512; let W := 8 * w; let t₀ := t - W
      let S_shell := oddDyadicShell (m + 1)
      let E_bad := S_shell.filter (fun u : ℕ =>
        ∀ t_s ≤ Nat.floor (α * (m : ℝ)), 2 ^ m₀ < Nat.iterate (collatzShortcutC c) t_s u)
      let E_pair : ℕ × ℕ → Finset ℕ := fun p => S_shell.filter (fun u : ℕ =>
        (syrHalvingTupleC c p.1 u).sum = p.2 ∧ syracuseTupleC (syrHalvingTupleC c p.1 u) < 16 * 2 ^ p.2 ∧
        ∀ t_s ≤ Nat.floor (α * (m : ℝ)), 2 ^ m₀ < Nat.iterate (collatzShortcutC c) t_s u)
      let B_box := (Finset.Icc t₀ t).biUnion fun s =>
        (Finset.Icc (2 * s - (s / M + 1)) (2 * s + (s / M + 1))).image (fun S_val => (s, S_val))
      have hpart : E_bad ⊆ ergodicWinBadC c M m ∪ B_box.biUnion E_pair := by
        intro u hu; dsimp only [E_bad] at hu; rw [Finset.mem_filter] at hu
        rw [Finset.mem_union]
        by_cases hgood : (∀ s ∈ Finset.Icc t₀ t,
            2 * s - (s / M + 1) ≤ (syrHalvingTupleC c s u).sum ∧
            (syrHalvingTupleC c s u).sum ≤ 2 * s + (s / M + 1)) ∧
            (∃ s ∈ Finset.Icc t₀ t,
              syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum)
        · right; rcases hgood with ⟨hsum_all, s, hs, hC_lt⟩; rw [Finset.mem_biUnion]
          exact ⟨(s, (syrHalvingTupleC c s u).sum),
            Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨_, Finset.mem_Icc.mpr (hsum_all s hs), rfl⟩⟩,
            Finset.mem_filter.mpr ⟨hu.1, rfl, hC_lt, hu.2⟩⟩
        · exact Or.inl (mem_ergodicWinBadC_iff.mpr ⟨hu.1, hgood⟩)
      have hpair_bd : ∀ p ∈ B_box, ((E_pair p).card : ℝ) ≤
          119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) := by
        rintro ⟨s, S_val⟩ hp; dsimp only [B_box] at hp; rw [Finset.mem_biUnion] at hp
        rcases hp with ⟨s', hs', hp_img⟩; rw [Finset.mem_image] at hp_img
        rcases hp_img with ⟨S', hS', heq⟩; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq.symm
        rw [Finset.mem_Icc] at hs' hS'
        refine erg_slice_stop_fixed_floor_card_bound_odd_c hc_odd hc3 α M m₀ m s S_val _ P hP_ge1 hM
          hm_4096M hc_m hs'.1 hs'.2 hS'.1 hS'.2 rfl
          (fun d hd => (hstep_budget m hm_ge_min s (Finset.mem_Icc.mpr hs') S_val
            (Finset.mem_Icc.mpr hS') d hd).2) (fun d hd => ?_)
        by_cases hk_lt : Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val) + d < m₀
        · rw [erg_odd_stop_empty_below_odd_c c α m₀ _ hk_lt, Finset.card_empty, Nat.cast_zero]; positivity
        · have hk10 : 10 * (Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val) + d) ≤ 9 * m := by
            have h3 := (hstep_budget m hm_ge_min s (Finset.mem_Icc.mpr hs') S_val (Finset.mem_Icc.mpr hS') d hd).1
            omega
          have hguard_k : 9 ^ (r + 1) * (Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val) + d) ≤ 10 ^ (r + 1) * m₀ := by
            have hstep_m : 10 * (9 ^ (r + 1) * (Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val) + d)) ≤
                10 * (10 ^ (r + 1) * m₀) :=
              calc 10 * (9 ^ (r + 1) * (Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val) + d))
                  = 9 ^ (r + 1) * (10 * (Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val) + d)) := by ring
                _ ≤ 9 ^ (r + 1) * (9 * m) := Nat.mul_le_mul_left _ hk10
                _ = 9 ^ (r + 2) * m := by rw [pow_succ]; ring
                _ ≤ 10 ^ (r + 2) * m₀ := hguard
                _ = 10 * (10 ^ (r + 1) * m₀) := by rw [pow_succ]; ring
            omega
          exact ih K m₀ _ hm₀ hc_m0 (by omega) hguard_k
      have hB_card : (B_box.card : ℝ) ≤ 2 * ((K + 1 : ℕ) : ℝ) ^ 2 := by
        have hlen_s : (Finset.Icc t₀ t).card ≤ K + 1 := by
          rw [Nat.card_Icc]; dsimp [t₀, t, W, w, q]; omega
        have h_each : ∀ s ∈ Finset.Icc t₀ t,
            ((Finset.Icc (2 * s - (s / M + 1)) (2 * s + (s / M + 1))).image (fun S_val => (s, S_val))).card ≤
              2 * (K + 1) := by
          intro s hs; rw [Finset.mem_Icc] at hs; refine (Finset.card_image_le).trans ?_
          have hm16 : s / M ≤ s / 16 := Nat.div_le_div_left hM (by decide)
          rw [Nat.card_Icc]; dsimp [t₀, t, W, w, q] at hs; omega
        have htot : B_box.card ≤ (K + 1) * (2 * (K + 1)) := le_trans Finset.card_biUnion_le
          (le_trans (Finset.sum_le_sum h_each) (by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hlen_s))
        exact_mod_cast (by linarith [show (K + 1) * (2 * (K + 1)) = 2 * (K + 1) ^ 2 by ring] : B_box.card ≤ 2 * (K + 1) ^ 2)
      have hwin_bd : ((ergodicWinBadC c M m).card : ℝ) ≤
          ((2 * m ^ 2 + 40 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) := by
        have hexp_le : (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ)) ≤
            (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hm0_le_m : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.not_lt.mp hm_lt
          have h256 : ((256 * M ^ 2 : ℕ) : ℝ) = 2 * ((128 * M ^ 2 : ℕ) : ℝ) := by
            rw [show 256 * M ^ 2 = 2 * (128 * M ^ 2) by ring, Nat.cast_mul]; norm_num
          have hm_nn : 0 ≤ (m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ) := by positivity
          have hm_div2 : (m₀ : ℝ) / (2 * ((128 * M ^ 2 : ℕ) : ℝ)) ≤
              (m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ) :=
            le_trans (div_le_div_of_nonneg_right hm0_le_m (by positivity))
              (by rw [show (m : ℝ) / (2 * ((128 * M ^ 2 : ℕ) : ℝ)) =
                    ((m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ)) / 2 by ring]; linarith)
          rw [h256, neg_div, neg_div]; linarith [hm_div2]
        exact (ergodicWinBadC_card_bound hc_odd hM hm_4096M).trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
      have htot_R : (E_bad.card : ℝ) ≤ ((ergodicWinBadC c M m).card : ℝ) + ∑ p ∈ B_box, ((E_pair p).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hpart).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left Finset.card_biUnion_le _))
      have hsum_pair : ∑ p ∈ B_box, ((E_pair p).card : ℝ) ≤
          238 * ((K + 1 : ℕ) : ℝ) ^ 2 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) :=
        calc ∑ p ∈ B_box, ((E_pair p).card : ℝ)
            ≤ ∑ _p ∈ B_box, 119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) :=
              Finset.sum_le_sum hpair_bd
          _ = (B_box.card : ℝ) * (119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * ((K + 1 : ℕ) : ℝ) ^ 2) * (119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right hB_card (by positivity)
          _ = 238 * ((K + 1 : ℕ) : ℝ) ^ 2 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) := by ring
      have hwin_absorb : ((2 * m ^ 2 + 40 : ℕ) : ℝ) ≤ 42 * ((K + 1 : ℕ) : ℝ) ^ 2 * P := by
        have hmK2 : m ^ 2 ≤ (K + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hK1 : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow 2 (K + 1) (by omega)
        have hnat : 2 * m ^ 2 + 40 ≤ 42 * (K + 1) ^ 2 :=
          calc 2 * m ^ 2 + 40 ≤ 2 * (K + 1) ^ 2 + 40 * (K + 1) ^ 2 :=
                Nat.add_le_add (Nat.mul_le_mul_left 2 hmK2) (by simpa using Nat.mul_le_mul_left 40 hK1)
            _ = 42 * (K + 1) ^ 2 := by ring
        have hR : ((2 * m ^ 2 + 40 : ℕ) : ℝ) ≤ 42 * ((K + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hnat
        calc ((2 * m ^ 2 + 40 : ℕ) : ℝ) ≤ 42 * ((K + 1 : ℕ) : ℝ) ^ 2 * 1 := by linarith
          _ ≤ 42 * ((K + 1 : ℕ) : ℝ) ^ 2 * P := mul_le_mul_of_nonneg_left hP_ge1 (by positivity)
      have hwin_step : ((2 * m ^ 2 + 40 : ℕ) : ℝ) * (2 : ℝ) ^ m *
            (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) ≤
          (42 * ((K + 1 : ℕ) : ℝ) ^ 2 * P) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwin_absorb (by positivity)) (by positivity)
      have hfin_mul : (280 * ((K + 1 : ℕ) : ℝ) ^ 2 * P) * (2 : ℝ) ^ m *
            (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) ≤
          ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1 + 1) * (2 : ℝ) ^ m *
            (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) := by
        rw [pow_succ' _ (r + 1)]
        have hcoeff : (280 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2 * P ≤ ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) * P := by
          linarith [mul_le_mul_of_nonneg_right (by norm_num : (280 : ℝ) ≤ 2 ^ 15)
            (by positivity : 0 ≤ ((K + 1 : ℕ) : ℝ) ^ 2 * P)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (by positivity)) (by positivity)
      linarith [htot_R, hwin_bd, hsum_pair, hwin_step, hfin_mul]

/-! ## 3. `c`-Independent Sharp Ergodic Stopping-Time Law & Finite-`N` Rate -/

/-- **Unconditional Odd-`c` Sharp Ergodic Stopping-Time Upper Law (`c`-Independent `C_ε`):**
For every `ε > 0`, produces a single `C_ε > 0` independent of `c` such that for every odd `c ≥ 1`
with `3 ∤ c`, almost all `n` hit `≤ exp (C_ε * (log (log n)) ^ 2)` within
`⌊(2 / (2 - log₂ 3) + ε) * Nat.log 2 n⌋₊` steps, with explicit finite-`N` rate. -/
theorem unconditional_odd_c_exact_ergodic_stopping_upper_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C_ε : ℝ, 0 < C_ε ∧ ∀ (c : ℕ), c % 2 = 1 → c % 3 ≠ 0 →
      let f_ε : ℕ → ℝ := fun n => Real.exp (C_ε * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))
      let τ_ε : ℕ → ℕ := fun n =>
        Nat.floor ((2 / (2 - Real.log 3 / Real.log 2) + ε) * (Nat.log 2 n : ℝ))
      let E_ε : Set ℕ := {n : ℕ | 1 ≤ n ∧
        ∀ t ≤ τ_ε n, f_ε n < ((Nat.iterate (collatzShortcutC c) t n : ℕ) : ℝ)}
      let K₀ := oddCMinShell c
      (∀ K : ℕ, K₀ ≤ K →
        dyadicShellDensity E_ε K ≤ (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ))) ∧
      HasDyadicShellDecay E_ε ∧
      HasNaturalDensityZero E_ε ∧
      HasNatDensityOne (fun n => ¬ (1 ≤ n ∧
        ∀ t ≤ τ_ε n, f_ε n < ((Nat.iterate (collatzShortcutC c) t n : ℕ) : ℝ))) ∧
      (∀ N : ℕ, max (2 ^ 128) (2 ^ (2 * K₀)) ≤ N →
        natDensity E_ε N ≤ 3 * (2 : ℝ) ^ (-(((Nat.log 2 (Nat.log 2 N)) ^ 2 : ℕ) : ℝ))) := by
  obtain ⟨M, m_min, hM, hm_min, hwin_step⟩ :=
    parameterised_checkpoint_window_and_ergodic_step_budget ε hε
  let L_ε : ℕ := max m_min (256 * M ^ 2)
  have hL_pos : 1 ≤ L_ε := le_trans (Nat.succ_le_of_lt (by positivity : 0 < 256 * M ^ 2)) (le_max_right _ _)
  let C_ε : ℝ := (L_ε : ℝ) * (2 ^ 30 : ℝ)
  refine ⟨C_ε, by dsimp [C_ε]; positivity, fun c hc_odd hc3 => ?_⟩
  dsimp only
  let α : ℝ := ergodicGamma + ε
  let f_ε : ℕ → ℝ := fun n => Real.exp (C_ε * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))
  let τ_ε : ℕ → ℕ := fun n => Nat.floor (α * (Nat.log 2 n : ℝ))
  let E_ε : Set ℕ := {n : ℕ | 1 ≤ n ∧ ∀ t ≤ τ_ε n, f_ε n < ((Nat.iterate (collatzShortcutC c) t n : ℕ) : ℝ)}
  let K₀ := oddCMinShell c
  have hα_ge1 : 1 ≤ α := by linarith [erg_gamma_bounds.1]
  have hstep_b : ∀ m : ℕ, m_min ≤ m →
      ∀ s ∈ Finset.Icc (10 * (m / 22) - 8 * (m / 512)) (10 * (m / 22)),
      ∀ S_val ∈ Finset.Icc (2 * s - (s / M + 1)) (2 * s + (s / M + 1)),
      ∀ d : ℕ, d ≤ 2 →
        10 * (Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val) + 3) ≤ 9 * m ∧
        S_val + Nat.floor (α * ((Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val) + d : ℕ) : ℝ)) ≤
          Nat.floor (α * (m : ℝ)) := by
    intro m hm s hs S_val hS d hd
    have hw := (hwin_step m hm).2 s hs S_val hS
    exact ⟨(hw.1 d hd).1, (hw.1 d hd).2.2⟩
  have hshell : ∀ K : ℕ, K₀ ≤ K →
      dyadicShellDensity E_ε K ≤ (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ)) := by
    intro K hK
    have hK4 : 4 ≤ K := le_trans (oddCMinShell_ge_four c) hK
    let v := Nat.log 2 K; let r := 8 * (v + 1); let m₀_base := 2 ^ 24 * (v + 1) ^ 2; let m₀ := L_ε * m₀_base
    have hm0_base_pos : 1 ≤ m₀_base :=
      Nat.mul_le_mul (by decide : 1 ≤ 2 ^ 24) (Nat.one_le_pow 2 (v + 1) (by omega))
    have hm₀_min : m_min ≤ m₀ := le_trans (le_max_left _ _) (Nat.le_mul_of_pos_right L_ε hm0_base_pos)
    have hc_m0 : 16 * c ≤ 2 ^ (m₀ / 32) :=
      (oddCMinShell_sixteen_mul_le c K hK).trans
        (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (Nat.le_mul_of_pos_left m₀_base hL_pos)))
    have hodd_bd : ∀ m : ℕ, m ≤ K →
        (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
            ∀ t ≤ Nat.floor (α * (m : ℝ)), 2 ^ m₀ < Nat.iterate (collatzShortcutC c) t u)).card : ℝ) ≤
          ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1) *
            (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) :=
      fun m hmK => odd_ergodic_stopping_hierarchy_odd_c hc_odd hc3 α M m_min hM hm_min hstep_b
        r K m₀ m hm₀_min hc_m0 hmK
        (le_trans (diag_guard_holds K m hmK) (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left m₀_base hL_pos)))
    have hτ_compat : ∀ a t_u : ℕ, a ≤ K →
        t_u ≤ Nat.floor (α * ((K - a : ℕ) : ℝ)) → t_u + a ≤ Nat.floor (α * (K : ℝ)) := by
      intro a t_u ha ht_u
      refine Nat.le_floor ?_
      have hfl := Nat.floor_le (by positivity : 0 ≤ α * ((K - a : ℕ) : ℝ))
      have htu_R : (t_u : ℝ) ≤ (Nat.floor (α * ((K - a : ℕ) : ℝ)) : ℝ) := by exact_mod_cast ht_u
      have hsub_R : ((K - a : ℕ) : ℝ) = (K : ℝ) - (a : ℝ) := Nat.cast_sub ha
      have h1 : (a : ℝ) ≤ α * (a : ℝ) := by nlinarith [hα_ge1, (Nat.cast_nonneg a : 0 ≤ (a : ℝ))]
      rw [hsub_R] at htu_R hfl
      rw [Nat.cast_add]; linarith
    have hfloor : ∀ n : ℕ, 2 ^ K ≤ n → ((2 ^ m₀ : ℕ) : ℝ) ≤ f_ε n := by
      intro n hn
      have hbase := two_pow_m0_le_quasi_polylog K n hK4 hn
      change ((2 ^ m₀_base : ℕ) : ℝ) ≤
        Real.exp ((2 ^ 30 : ℝ) * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ)) at hbase
      have hpow_eq : ((2 ^ m₀ : ℕ) : ℝ) = (((2 ^ m₀_base : ℕ) : ℝ)) ^ L_ε := by
        dsimp [m₀]; rw [mul_comm L_ε m₀_base, pow_mul, Nat.cast_pow]
      rw [hpow_eq]
      calc (((2 ^ m₀_base : ℕ) : ℝ)) ^ L_ε
          ≤ (Real.exp ((2 ^ 30 : ℝ) * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))) ^ L_ε :=
            pow_le_pow_left₀ (by positivity) hbase L_ε
        _ = Real.exp ((L_ε : ℝ) * ((2 ^ 30 : ℝ) * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))) :=
            (Real.exp_nat_mul _ L_ε).symm
        _ = f_ε n := by dsimp [f_ε, C_ε]; rw [← mul_assoc]
    have hlift := even_to_odd_param_stop_lift_odd_c c m₀ K
      (fun m => Nat.floor (α * (m : ℝ))) (fun k => Nat.floor (α * (k : ℝ)))
      hτ_compat f_ε E_ε
      (((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1))
      ((2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ))) (by positivity) (by positivity)
      (fun _ hn => hn) hfloor hodd_bd
    have hexp_le : (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ (-(m₀_base : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hL_ge : ((256 * M ^ 2 : ℕ) : ℝ) ≤ (L_ε : ℝ) := by exact_mod_cast le_max_right m_min (256 * M ^ 2)
      have hD_pos : (0 : ℝ) < ((256 * M ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by positivity : 0 < 256 * M ^ 2)
      have h1 : (m₀_base : ℝ) ≤ (m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ) := by
        rw [le_div_iff₀ hD_pos]; dsimp [m₀]; push_cast
        have := mul_le_mul_of_nonneg_right hL_ge (by positivity : 0 ≤ (m₀_base : ℝ))
        push_cast at this; linarith
      have h2 : (m₀_base : ℝ) / ((2 ^ 16 : ℕ) : ℝ) ≤ (m₀_base : ℝ) :=
        div_le_self (by positivity) (by norm_num)
      rw [neg_div, neg_div]; linarith
    exact (hlift.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))).trans (diag_exp_absorption K)
  obtain ⟨⟨hdec, hnat0, hnat1⟩, hfin⟩ := odd_c_quasi_polylog_shell_decay_and_nat_density_one E_ε
    (fun n => ¬ (1 ≤ n ∧ ∀ t ≤ τ_ε n, f_ε n < ((Nat.iterate (collatzShortcutC c) t n : ℕ) : ℝ)))
    (by ext n; simp [E_ε]) K₀ (oddCMinShell_ge_four c) hshell
  exact ⟨hshell, hdec, hnat0, hnat1, hfin⟩

/-! ## 4. Principal Declaration `#238` (`0` Axioms, Honest Scope) -/

/-- **Principal Declaration `#238` (`0` Axioms):**
Bundles exact cardinality invariance `|ergodicWinBadC c M m| = |ergodicWinBad M m|`, the odd-`c`
parameterised ergodic stopping-time hierarchy, the `c`-independent sharp ergodic stopping-time
upper law (`2 / (2 - log₂ 3) + ε`) with explicit finite-`N` rates across all odd `c ≥ 1` with
`3 ∤ c`, and `collatz_conjecture_closed = false`. -/
theorem odd_c_exact_ergodic_stopping_law_and_finite_N_rate_core :
    (∀ (c M m : ℕ), c % 2 = 1 → 16 ≤ M → 4096 * M ^ 2 ≤ m →
      (ergodicWinBadC c M m).card = (ergodicWinBad M m).card ∧
      ((ergodicWinBadC c M m).card : ℝ) ≤
        ((2 * m ^ 2 + 40 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, 0 < C_ε ∧ ∀ (c : ℕ), c % 2 = 1 → c % 3 ≠ 0 →
      let f_ε : ℕ → ℝ := fun n => Real.exp (C_ε * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))
      let τ_ε : ℕ → ℕ := fun n =>
        Nat.floor ((2 / (2 - Real.log 3 / Real.log 2) + ε) * (Nat.log 2 n : ℝ))
      let E_ε : Set ℕ := {n : ℕ | 1 ≤ n ∧
        ∀ t ≤ τ_ε n, f_ε n < ((Nat.iterate (collatzShortcutC c) t n : ℕ) : ℝ)}
      let K₀ := oddCMinShell c
      (∀ K : ℕ, K₀ ≤ K →
        dyadicShellDensity E_ε K ≤ (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ))) ∧
      HasDyadicShellDecay E_ε ∧
      HasNaturalDensityZero E_ε ∧
      HasNatDensityOne (fun n => ¬ (1 ≤ n ∧
        ∀ t ≤ τ_ε n, f_ε n < ((Nat.iterate (collatzShortcutC c) t n : ℕ) : ℝ))) ∧
      (∀ N : ℕ, max (2 ^ 128) (2 ^ (2 * K₀)) ≤ N →
        natDensity E_ε N ≤ 3 * (2 : ℝ) ^ (-(((Nat.log 2 (Nat.log 2 N)) ^ 2 : ℕ) : ℝ)))) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ _ _ hc hM hm => ⟨ergodicWinBadC_card_eq hc hM hm, ergodicWinBadC_card_bound hc hM hm⟩,
   unconditional_odd_c_exact_ergodic_stopping_upper_bound,
   ⟨false, rfl⟩⟩

end PostTaoBridge.OddCErgodicStoppingLawCore

-- APAF Bioinformatics | OddCErgodicStoppingLawCore.lean | Approved | 2026-12-24
