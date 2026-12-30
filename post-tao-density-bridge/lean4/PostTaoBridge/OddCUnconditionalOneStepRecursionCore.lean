/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import PostTaoBridge.OddCTwistedProposition117Core
import PostTaoBridge.OddCShaikMazurTwoPieceStitchCore

/-!
# Unconditional Odd-`c` One-Step Log-Window Recursion at `c_s = 1 / 8` (Lever 1 Part 1, `PT #328`)

Discharges Mazur's one-step log-window recursion unconditionally (`0` custom axioms, zero
`MeasureTheory`, zero `sorryAx`, zero `native_decide`, zero `maxHeartbeats`, zero `maxRecDepth`)
for every odd `c ≥ 1` with `3 ∤ c` (including `c = 1`), at `c_s = c_stab = 1 / 8` (`5x` Nashida/Mazur's
`1 / 40`), directly from `tao_twisted_proposition_1_17_uncond` (`OddCTwistedProposition117Core`),
public first-passage lemmas in `OddCFirstPassage*`, and `excShortcutC_of_oddSyracuseBadSetC`/`eC` in
`OddCShaikMazurTwoPieceStitchCore` (zero conditional `OddCShaik*` assumptions used).

Category: `unconditional_lever1_one_step_recursion_cs_one_eighth` (`is_unconditional = true`).
Attribution: Nashida (`doi:10.5281/zenodo.22986670`, `22986677`, tag `r8`), Shaik (`SSRN 7290240`,
`aiXiv:2610.02411`), Mazur (`aiXiv:2609.01706`), Allikvere (`doi:10.5281/zenodo.21499244`),
El Jaouhari (`doi:10.5281/zenodo.23377671`, `24143728`), Tao (`arXiv:1909.03562`).
Honest scope: `collatz_conjecture_closed = false`. (Refactor note: exposing `(α_stab, c_stab)`
publicly in `OddCFirstPassageStabilizationMainCore.lean` trims Section 3 cleanly in Phase 2.)
-/

namespace PostTaoBridge.OddCUnconditionalOneStepRecursionCore

open scoped BigOperators
open Real
open PostTaoBridge.TwoThreeAdicResonanceDecoupling PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSection6StepDecay PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.OddCHalvingTupleTransferBase PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCModularTwistedTransferCore PostTaoBridge.OddCLogAveragingPassOptBase
open PostTaoBridge.OddCLogAveragingOddShellsAndBijectionCore
open PostTaoBridge.OddCFirstPassageChernoffAndParamsBase
open PostTaoBridge.OddCFirstPassageShellBadTailCore PostTaoBridge.OddCFirstPassageNoneTailCore
open PostTaoBridge.OddCFirstPassageCoarseCouplingCore
open PostTaoBridge.OddCFirstPassageBadTrajAndInteriorCore
open PostTaoBridge.OddCFirstPassageTrajGoodBackwardCore
open PostTaoBridge.OddCFirstPassageFineOscillationCore PostTaoBridge.OddCFirstPassageFineOscTailCore
open PostTaoBridge.OddCFirstPassageStabilizationMainCore
open PostTaoBridge.OddCTwistedProposition117Core PostTaoBridge.OddCShaikMazurTwoPieceStitchCore

noncomputable section
open Classical

/-! ## 1. Log-Weighted Odd-Shell Bad Probability & First-Passage Conservation Law -/

/-- Log-weighted probability that an odd integer in `oddShell y α_stab` stays strictly above `N0`. -/
noncomputable def pWinC (c N0 : ℕ) (y : ℝ) : ℝ :=
  ∑ n ∈ (oddShell y α_stab).filter (fun n => ∀ t : ℕ, N0 < (syrOddStepC c)^[t] n),
    oddShellPMF y α_stab n

/-- Standard Collatz map literal check (`if n % 2 = 0 then n / 2 else 3 * n + 1`). -/
def collatzStep (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

theorem collatzStep_eq_shortcut_one (n : ℕ) :
    (n % 2 = 0 → collatzStep n = collatzShortcutC 1 n) ∧
    (n % 2 = 1 → collatzStep n = 2 * collatzShortcutC 1 n) := by
  unfold collatzStep collatzShortcutC
  exact ⟨fun h => by simp [h], fun h => by simp [show ¬ n % 2 = 0 by omega]; omega⟩

theorem oddShellPMF_nonneg (y α : ℝ) (n : ℕ) : 0 ≤ oddShellPMF y α n := by
  unfold oddShellPMF oddShellWeight; split_ifs
  · exact div_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  · exact le_rfl

theorem pWinC_eq_passDistC_none (c N0 : ℕ) (y : ℝ) :
    pWinC c N0 y = passDistC c N0 (oddShellPMF y α_stab) (oddShell y α_stab) none := by
  unfold pWinC passDistC; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ => ?_
  have hiff : (∀ t : ℕ, N0 < (syrOddStepC c)^[t] n) ↔ passOptC c N0 n = none := by
    rw [passOptC_eq_none_iff]
    exact ⟨fun h ⟨t, ht⟩ => (not_le_of_gt (h t)) ht, fun h t => by by_contra hle; exact h ⟨t, not_lt.mp hle⟩⟩
  by_cases hb : ∀ t : ℕ, N0 < (syrOddStepC c)^[t] n
  · simp [hb, hiff.mp hb]
  · simp [hb, show passOptC c N0 n ≠ none from fun hn => hb (hiff.mpr hn)]

theorem pWinC_nonneg (c N0 : ℕ) (y : ℝ) : 0 ≤ pWinC c N0 y :=
  Finset.sum_nonneg fun n _ => oddShellPMF_nonneg y α_stab n

theorem pWinC_le_one (c N0 : ℕ) (y : ℝ) : pWinC c N0 y ≤ 1 := by
  unfold pWinC
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun n _ _ => oddShellPMF_nonneg y α_stab n)).trans ?_
  unfold oddShellPMF; by_cases hw : oddShellWeight y α_stab = 0
  · simp [hw]
  · have hw_pos : 0 < oddShellWeight y α_stab :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => by positivity) (Ne.symm hw)
    exact le_of_eq <| (show _ = (∑ n ∈ oddShell y α_stab, (n : ℝ)⁻¹) / oddShellWeight y α_stab by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun n hn => by simp [hn]).trans (div_self hw_pos.ne')

theorem pWinC_mono_N0 (c : ℕ) {N0 N1 : ℕ} (hN : N0 ≤ N1) (y : ℝ) :
    pWinC c N1 y ≤ pWinC c N0 y :=
  Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => by
    rcases Finset.mem_filter.mp hn with ⟨hmem, hall⟩
    exact Finset.mem_filter.mpr ⟨hmem, fun t => lt_of_le_of_lt hN (hall t)⟩)
    (fun n _ _ => oddShellPMF_nonneg y α_stab n)

/-- Exact first-passage conservation identity whenever `N0 ≤ B`. -/
theorem pWinC_passOptC_identity (c N0 B : ℕ) (hNB : N0 ≤ B) (y : ℝ) :
    pWinC c N0 y =
      passDistC c B (oddShellPMF y α_stab) (oddShell y α_stab) none +
      ∑ z ∈ Finset.Icc 0 B,
        if (∀ t : ℕ, N0 < (syrOddStepC c)^[t] z)
        then passDistC c B (oddShellPMF y α_stab) (oddShell y α_stab) (some z) else 0 := by
  let S := oddShell y α_stab; let μ := oddShellPMF y α_stab
  let bad : ℕ → Prop := fun z => ∀ t : ℕ, N0 < (syrOddStepC c)^[t] z
  have hpoint : ∀ n ∈ S, (if bad n then μ n else 0) =
      (if passOptC c B n = none then μ n else 0) +
      ∑ z ∈ Finset.Icc 0 B, if bad z then (if passOptC c B n = some z then μ n else 0) else 0 := by
    intro n _; cases hp : passOptC c B n with
    | none =>
      have hnb : bad n := fun t => by
        by_contra hle; exact ((passOptC_eq_none_iff c B n).mp hp) ⟨t, le_trans (not_lt.mp hle) hNB⟩
      simp [hnb]
    | some z =>
      have hz_mem : z ∈ Finset.Icc 0 B := Finset.mem_Icc.mpr ⟨Nat.zero_le _, passOptC_some_le hp⟩
      have hex : ∃ t : ℕ, (syrOddStepC c)^[t] n ≤ B := by
        unfold passOptC at hp; split_ifs at hp with h
        exact h
      let τ := Nat.find hex
      have hz_eq : z = (syrOddStepC c)^[τ] n := by
        unfold passOptC at hp; simp only [hex, ↓reduceDIte, Option.some.injEq] at hp; exact hp.symm
      have hiff : bad n ↔ bad z :=
        ⟨fun hbn t => by rw [hz_eq, ← Function.iterate_add_apply]; exact hbn (t + τ),
         fun hbz t => by
           by_cases hlt : t < τ
           · exact lt_of_le_of_lt hNB (not_le.mp (Nat.find_min hex hlt))
           · rw [show (syrOddStepC c)^[t] n = (syrOddStepC c)^[t - τ] z by
               rw [hz_eq, ← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.not_lt.mp hlt)]]
             exact hbz (t - τ)⟩
      simp only [reduceCtorEq, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single z]
      · by_cases hbz : bad z <;> [simp [hbz, hiff.mpr hbz]; simp [hbz, show ¬ bad n from fun h => hbz (hiff.mp h)]]
      · intro z' _ hz'ne; by_cases hbz' : bad z' <;> simp [hbz', Ne.symm hz'ne]
      · intro hnot; exact absurd hz_mem hnot
  calc pWinC c N0 y = ∑ n ∈ S, (if bad n then μ n else 0) := by unfold pWinC; rw [Finset.sum_filter]
    _ = passDistC c B μ S none + ∑ z ∈ Finset.Icc 0 B, ∑ n ∈ S,
          if bad z then (if passOptC c B n = some z then μ n else 0) else 0 := by
        rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib]; congr 1; exact Finset.sum_comm
    _ = _ := by
        congr 1; refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hbz : bad z
        · change (∑ n ∈ S, if bad z then (if passOptC c B n = some z then μ n else 0) else 0) =
            if bad z then passDistC c B μ S (some z) else 0
          simp [hbz, passDistC]
        · change (∑ n ∈ S, if bad z then (if passOptC c B n = some z then μ n else 0) else 0) =
            if bad z then passDistC c B μ S (some z) else 0
          simp [hbz]

/-! ## 2. Unconditional Dyadic-Block Dominance at `α_stab = 51 / 50` -/

/-- Explicit window threshold `Y_dom = 2 ^ 500` and constant `C_dom = 16` at `α_stab = 51 / 50`. -/
noncomputable def Y_dom_stab : ℝ := (2 : ℝ) ^ (500 : ℝ)
def C_dom_stab : ℝ := 16
theorem Y_dom_stab_pos : 0 < Y_dom_stab := Real.rpow_pos_of_pos (by norm_num) 500
theorem C_dom_stab_pos : 0 < C_dom_stab := by unfold C_dom_stab; norm_num

/-- **Unconditional Dyadic-Block Dominance (`α_stab = 51 / 50`, `Y_dom = 2^500`, `C_dom = 16`).** -/
theorem pWinC_le_dyadic_blocks {c : ℕ} (hc_odd : c % 2 = 1) (N0 : ℕ) (_hN0 : 1 ≤ N0)
    (y : ℝ) (hy : Y_dom_stab ≤ y) (B : ℝ)
    (hB : ∀ ℓ ∈ Finset.Icc (Nat.log 2 ⌈y⌉₊) (Nat.log 2 ⌈y ^ α_stab⌉₊), eC c N0 (ℓ + 1) ≤ B) :
    pWinC c N0 y ≤ C_dom_stab * B := by
  have hy_pos : 0 < y := lt_of_lt_of_le Y_dom_stab_pos hy
  have hy8 : 8 ≤ y := le_trans ((by norm_num : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ)).trans_le
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))) hy
  have hy2 : 2 ≤ y := by linarith
  have hlog2_lo : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogy_ge : 250 ≤ Real.log y := by
    have h1 := Real.log_le_log Y_dom_stab_pos hy
    change Real.log ((2 : ℝ) ^ (500 : ℝ)) ≤ Real.log y at h1; rw [Real.log_rpow (by norm_num)] at h1; linarith
  have h1024 : (1024 : ℝ) ≤ y ^ ((1 : ℝ) / 50) := by
    have h1 := Real.rpow_le_rpow Y_dom_stab_pos.le hy (by norm_num : (0 : ℝ) ≤ 1 / 50)
    change ((2 : ℝ) ^ (500 : ℝ)) ^ ((1 : ℝ) / 50) ≤ y ^ ((1 : ℝ) / 50) at h1
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
    have h2 : (2 : ℝ) ^ ((500 : ℝ) * (1 / 50)) = 1024 := by
      rw [show (500 : ℝ) * (1 / 50) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    linarith
  have hYa_ge : 1024 * y ≤ y ^ α_stab := by
    rw [show α_stab = 1 + 1 / 50 by unfold α_stab; norm_num, Real.rpow_add hy_pos, Real.rpow_one]
    linarith [mul_le_mul_of_nonneg_left h1024 hy_pos.le]
  have hgap : ⌈y⌉₊ + 4 ≤ ⌈y ^ α_stab⌉₊ := by
    exact_mod_cast (by linarith [Nat.ceil_lt_add_one hy_pos.le, Nat.le_ceil (y ^ α_stab)] :
      (⌈y⌉₊ : ℝ) + 4 ≤ (⌈y ^ α_stab⌉₊ : ℝ))
  have hw_pos : 0 < oddShellWeight y α_stab := oddShellWeight_pos hy2 (by omega)
  have hw_lo : Real.log y / 125 ≤ oddShellWeight y α_stab := by
    have hb := (oddShellWeight_bounds hy2 (by norm_num [α_stab]) hgap).1
    have h4y : 4 / y ≤ 1 / 2 := (div_le_iff₀ hy_pos).mpr (by linarith)
    rw [show (α_stab - 1) * Real.log y / 2 = Real.log y / 100 by unfold α_stab; ring] at hb; linarith
  set ℓ₀ := Nat.log 2 ⌈y⌉₊; set ℓ₁ := Nat.log 2 ⌈y ^ α_stab⌉₊
  have hℓ01 : ℓ₀ ≤ ℓ₁ := Nat.log_mono_right (Nat.ceil_mono (by linarith))
  have hB_nn : 0 ≤ B := le_trans (eC_nonneg c N0 (ℓ₀ + 1)) (hB ℓ₀ (Finset.mem_Icc.mpr ⟨le_rfl, hℓ01⟩))
  have hcard_bd : ((Finset.Icc ℓ₀ ℓ₁).card : ℝ) ≤ (13 / 250 : ℝ) * Real.log y := by
    have hℓ0_lo : Real.log y < ((ℓ₀ : ℝ) + 1) * Real.log 2 := by
      have h2 := Real.log_lt_log hy_pos (lt_of_le_of_lt (Nat.le_ceil y)
        (by exact_mod_cast Nat.lt_pow_succ_log_self (by decide) ⌈y⌉₊ : (⌈y⌉₊ : ℝ) < 2 ^ (ℓ₀ + 1)))
      rw [Real.log_pow] at h2; push_cast at h2; exact h2
    have hℓ1_hi : (ℓ₁ : ℝ) * Real.log 2 ≤ Real.log 2 + α_stab * Real.log y := by
      have hb_ne : ⌈y ^ α_stab⌉₊ ≠ 0 := by have := Nat.ceil_pos.mpr hy_pos; omega
      have h1a : (2 : ℝ) ^ ℓ₁ ≤ (⌈y ^ α_stab⌉₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hb_ne
      have h1b : (⌈y ^ α_stab⌉₊ : ℝ) ≤ 2 * y ^ α_stab := by linarith [Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hy_pos α_stab).le]
      have h3 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ ℓ₁) (h1a.trans h1b)
      rw [Real.log_pow, Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hy_pos α_stab).ne', Real.log_rpow hy_pos] at h3; exact h3
    have hlog2_pos : 0 < Real.log 2 := by linarith
    have hdiff_le : ((ℓ₁ - ℓ₀ : ℕ) : ℝ) ≤ 2 + (α_stab - 1) * Real.log y / Real.log 2 := by
      rw [← mul_le_mul_iff_left₀ hlog2_pos, show (2 + (α_stab - 1) * Real.log y / Real.log 2) * Real.log 2 =
        2 * Real.log 2 + (α_stab - 1) * Real.log y by field_simp [hlog2_pos.ne'], Nat.cast_sub hℓ01]; linarith
    have hratio : (α_stab - 1) * Real.log y / Real.log 2 ≤ Real.log y / 25 := by
      rw [show α_stab - 1 = 1 / 50 by unfold α_stab; norm_num, div_le_div_iff₀ hlog2_pos (by norm_num)]; nlinarith
    rw [Nat.card_Icc, show ℓ₁ + 1 - ℓ₀ = (ℓ₁ - ℓ₀) + 1 by omega, Nat.cast_add, Nat.cast_one]; linarith
  let Bad := (oddShell y α_stab).filter (fun n => ∀ t : ℕ, N0 < (syrOddStepC c)^[t] n)
  let blk (ℓ : ℕ) := Bad.filter (fun n => Nat.log 2 n = ℓ)
  have hcover : Bad ⊆ (Finset.Icc ℓ₀ ℓ₁).biUnion blk := fun n hn => by
    have hico := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
    exact Finset.mem_biUnion.mpr ⟨Nat.log 2 n, Finset.mem_Icc.mpr ⟨Nat.log_mono_right hico.1, Nat.log_mono_right hico.2.le⟩,
      Finset.mem_filter.mpr ⟨hn, rfl⟩⟩
  have hblk_bd : ∀ ℓ ∈ Finset.Icc ℓ₀ ℓ₁, ∑ n ∈ blk ℓ, (n : ℝ)⁻¹ ≤ 2 * B := fun ℓ hℓ => by
    have hsub : blk ℓ ⊆ (Finset.range (2 ^ (ℓ + 1))).filter (ExcShortcutC c N0) := fun n hn => by
      rcases Finset.mem_filter.mp hn with ⟨hnb, hlogn⟩
      rcases Finset.mem_filter.mp hnb with ⟨hns, hall⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [← hlogn]; exact Nat.lt_pow_succ_log_self (by decide) n),
        excShortcutC_of_oddSyracuseBadSetC hc_odd ⟨oddShell_pos hy2 hns, (Finset.mem_filter.mp hns).2, hall⟩⟩
    have hterm : ∀ n ∈ blk ℓ, (n : ℝ)⁻¹ ≤ 2 / (2 : ℝ) ^ (ℓ + 1) := fun n hn => by
      have hn_pos : 1 ≤ n := oddShell_pos hy2 (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
      have hpow : (2 : ℝ) ^ ℓ ≤ (n : ℝ) := by
        have hnat : 2 ^ ℓ ≤ n := by rw [← (Finset.mem_filter.mp hn).2]; exact Nat.pow_log_le_self 2 (by omega)
        exact_mod_cast hnat
      exact (inv_anti₀ (by positivity) hpow).trans_eq
        (by rw [pow_succ']; field_simp [show (2 : ℝ) ^ ℓ ≠ 0 by positivity])
    calc ∑ n ∈ blk ℓ, (n : ℝ)⁻¹ ≤ ((blk ℓ).card : ℝ) * (2 / (2 : ℝ) ^ (ℓ + 1)) :=
          (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (EC c N0 (2 ^ (ℓ + 1)) : ℝ) * (2 / (2 : ℝ) ^ (ℓ + 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
      _ = 2 * eC c N0 (ℓ + 1) := by unfold eC; ring
      _ ≤ 2 * B := mul_le_mul_of_nonneg_left (hB ℓ hℓ) (by norm_num)
  have hsum_inv : ∑ n ∈ Bad, (n : ℝ)⁻¹ ≤ C_dom_stab * B * oddShellWeight y α_stab := by
    calc ∑ n ∈ Bad, (n : ℝ)⁻¹ ≤ ∑ ℓ ∈ Finset.Icc ℓ₀ ℓ₁, ∑ n ∈ blk ℓ, (n : ℝ)⁻¹ :=
          (Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)).trans (sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity))
      _ ≤ ((Finset.Icc ℓ₀ ℓ₁).card : ℝ) * (2 * B) := (Finset.sum_le_sum hblk_bd).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ ((13 / 250 : ℝ) * Real.log y) * (2 * B) := mul_le_mul_of_nonneg_right hcard_bd (by linarith)
      _ ≤ 13 * B * oddShellWeight y α_stab := by
          rw [show ((13 / 250 : ℝ) * Real.log y) * (2 * B) = 13 * B * (Real.log y / 125) by ring]
          exact mul_le_mul_of_nonneg_left hw_lo (by linarith)
      _ ≤ C_dom_stab * B * oddShellWeight y α_stab := by unfold C_dom_stab; nlinarith [mul_nonneg hB_nn hw_pos.le]
  rw [show pWinC c N0 y = (∑ n ∈ Bad, (n : ℝ)⁻¹) / oddShellWeight y α_stab by
    unfold pWinC; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun n hn => by unfold oddShellPMF; simp [(Finset.mem_filter.mp hn).1],
    div_le_iff₀ hw_pos]; exact hsum_inv

/-! ## 3. Explicit `(α_stab, c_stab = 1 / 8)` First-Passage Stabilisation -/

private lemma projMod3Pow_mulOddCEquiv_symm_eq {c k₀ k₁ : ℕ} (hc3 : c % 3 ≠ 0) (hk : k₀ ≤ k₁) (u : ℕ) :
    have := neZero_three_pow k₁; have := neZero_three_pow k₀
    projMod3Pow k₁ k₀ hk ((mulOddCEquiv (c : ℤ) k₁ (by omega)).symm (u : ZMod (3 ^ k₁))) =
      (mulOddCEquiv (c : ℤ) k₀ (by omega)).symm (u : ZMod (3 ^ k₀)) := by
  have := neZero_three_pow k₁; have := neZero_three_pow k₀
  apply (mulOddCEquiv (c : ℤ) k₀ (by omega)).injective; rw [Equiv.apply_symm_apply]
  change ((c : ℤ) : ZMod (3 ^ k₀)) * projMod3Pow k₁ k₀ hk ((mulOddCEquiv (c : ℤ) k₁ (by omega)).symm (u : ZMod (3 ^ k₁))) = (u : ZMod (3 ^ k₀))
  rw [show ((c : ℤ) : ZMod (3 ^ k₀)) = projMod3Pow k₁ k₀ hk ((c : ℤ) : ZMod (3 ^ k₁)) from (map_intCast _ _).symm, ← map_mul]
  change projMod3Pow k₁ k₀ hk ((mulOddCEquiv (c : ℤ) k₁ (by omega)) ((mulOddCEquiv (c : ℤ) k₁ (by omega)).symm (u : ZMod (3 ^ k₁)))) = _
  rw [Equiv.apply_symm_apply]; exact map_natCast _ _

private lemma coarse_step4_explicit {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {x Y C_osc : ℝ} (hC_osc_pos : 0 < C_osc)
    (hosc : ∀ k₀ k₁ m : ℕ, 1 ≤ k₀ → ∀ (hk01 : k₀ ≤ k₁), k₁ ≤ m →
      (have := neZero_three_pow k₁; have := neZero_three_pow k₀
       ∑ w : ZMod (3 ^ k₁), |syracIterDist m k₁ w - 1 / (3 : ℝ) ^ (k₁ - k₀) *
           syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w)| ≤ C_osc * (k₀ : ℝ) ^ (-((40 : ℕ) : ℝ))))
    (hx : X₀_stab_c c ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    let B := ⌊x⌋₊; let L := Nat.log 2 B; let k_c := tk_coarse L; let a := ⌈Y⌉₊; let b := ⌈Y ^ α_stab⌉₊
    ∑ z ∈ Finset.Icc 0 B, |sumCoarseTC_dist c B a b L z hc3 / oddShellWeight Y α_stab -
      sumCoarseTC_osc c B a b L k_c z hc3 / oddShellWeight Y α_stab| ≤
      ((8 : ℝ) ^ 21 * (201 : ℝ) ^ 40 * C_osc * 2) * (Real.log x) ^ (-c_stab) := by
  intro B L k_c a b; set M := tM_max L
  have hx0 : X₀_stab ≤ x := le_trans (X₀_stab_le_X₀_stab_c c) hx
  have hf := two_pow_32_shell_facts hx0 hY_lo hY_hi; dsimp only at hf
  obtain ⟨hc_L, hL, _, _⟩ := c_shell_log_facts hx
  have hw_pos : 0 < oddShellWeight Y α_stab := oddShellWeight_pos hf.2.2.1 (by have := hf.2.2.2.1; omega)
  have hw_ge1 : 1 ≤ oddShellWeight Y α_stab := by
    have : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith [(oddShellWeight_shell_ge hx0 hY_lo hY_hi).1]
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by have : 2 ^ 32 ≤ L := hL; omega)
  have hM_le_L : M ≤ L := by dsimp [M, tM_max]; have := Nat.mul_div_le L 33; omega
  have hk_pos : 1 ≤ k_c := by have : 2 ^ 32 ≤ L := hL; dsimp [k_c, tk_coarse]; omega
  have hk_lt_L : L ≤ 201 * k_c := by
    have := Nat.lt_div_mul_add (by decide : 0 < 200) (a := L)
    have h2 : 200 ≤ k_c := by have : 2 ^ 32 ≤ L := hL; dsimp [k_c, tk_coarse]; omega
    dsimp [k_c, tk_coarse] at h2 ⊢; omega
  have h2tt_le : (2 : ℝ) ^ tt_log L ≤ 8 * (L : ℝ) := by
    have := Nat.pow_log_le_self 2 (by omega : L + 2 ≠ 0)
    have heq : 2 ^ tt_log L = 4 * 2 ^ Nat.log 2 (L + 2) := by dsimp [tt_log]; rw [pow_add]; ring
    have hL2 : 2 ≤ L := by have : 2 ^ 32 ≤ L := hL; omega
    exact_mod_cast le_trans (by omega : 2 ^ tt_log L ≤ 4 * (L + 2)) (by omega : 4 * (L + 2) ≤ 8 * L)
  have h2D_le : (2 : ℝ) ^ tD_jump L ≤ (8 : ℝ) ^ 20 * (L : ℝ) ^ 20 := by
    dsimp [tD_jump]; rw [mul_comm 20, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) h2tt_le 20).trans_eq (mul_pow _ _ 20)
  let sd (k : ℕ) (u : ℕ) : ℝ :=
    have := neZero_three_pow k; syracIterDist k k ((mulOddCEquiv (c : ℤ) k (by omega)).symm (u : ZMod (3 ^ k)))
  let term (m' z : ℕ) (l₁ : List ℕ) : ℝ :=
    ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * |sd m' (zMidOfC c L z l₁) - (1 / (3 : ℝ) ^ (m' - k_c)) * sd k_c (zMidOfC c L z l₁)|
  have herr_m : ∀ m' ∈ Finset.Icc (k_c + 1) M,
      ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinsetC c B z hc3, term m' z l₁ ≤
        2 * (2 : ℝ) ^ tD_jump L * (C_osc * (k_c : ℝ) ^ (-(40 : ℝ))) := fun m' hm' => by
    rcases Finset.mem_Icc.mp hm' with ⟨hm_lo, hm_hi⟩; have hmk : k_c ≤ m' := by omega
    have : NeZero (3 ^ m') := neZero_three_pow m'; have : NeZero (3 ^ k_c) := neZero_three_pow k_c
    let baseErr : ZMod (3 ^ m') → ℝ := fun w =>
      |syracIterDist m' m' w - (1 / (3 : ℝ) ^ (m' - k_c)) * syracIterDist m' k_c (projMod3Pow m' k_c hmk w)|
    let errFun : ZMod (3 ^ m') → ℝ := fun u => baseErr ((mulOddCEquiv (c : ℤ) m' (by omega)).symm u)
    have heq_osc : ∀ z l₁, term m' z l₁ = ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * errFun ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) :=
      fun z l₁ => by dsimp only [term, sd, errFun, baseErr]; rw [projMod3Pow_mulOddCEquiv_symm_eq hc3 hmk, syracIterDist_eq_of_le hmk]
    simp_rw [heq_osc]
    have hsz := sum_z_l1_zmid_error_le_odd_c hc_odd hc3 hL hc_L hm_hi errFun (fun _ => abs_nonneg _)
    dsimp only at hsz; rw [Equiv.sum_comp (mulOddCEquiv (c : ℤ) m' (by omega)).symm baseErr] at hsz
    have hosc_bd := hosc k_c m' m' hk_pos hmk le_rfl; dsimp only at hosc_bd; push_cast at hosc_bd
    exact hsz.trans (mul_le_mul_of_nonneg_left hosc_bd (by positivity))
  have hsum_z_bd : ∑ z ∈ Finset.Icc 0 B, |sumCoarseTC_dist c B a b L z hc3 - sumCoarseTC_osc c B a b L k_c z hc3| ≤
      (M : ℝ) * (2 * (2 : ℝ) ^ tD_jump L * (C_osc * (k_c : ℝ) ^ (-(40 : ℝ)))) := by
    have htri : ∀ z ∈ Finset.Icc 0 B, |sumCoarseTC_dist c B a b L z hc3 - sumCoarseTC_osc c B a b L k_c z hc3| ≤
        ∑ m' ∈ Finset.Icc (k_c + 1) M, ∑ l₁ ∈ GoodCoarseFinsetC c B z hc3, term m' z l₁ := fun z _ => by
      unfold sumCoarseTC_dist sumCoarseTC_osc; rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun l₁ hl₁ => ?_).trans_eq Finset.sum_comm
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun m' hm' => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans (Finset.Icc_subset_Icc le_rfl (Nat.sub_le _ _)))
          fun _ _ _ => by dsimp only [term]; positivity)
      have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1
      have hzp : (0 : ℝ) < (zMidOfC c L z l₁ : ℝ) := Nat.cast_pos.mpr (coarseValidC_zMid_props hc_odd hc3 hL hc_L (mem_goodCoarseFinsetC_iff.mp hl₁).2).1
      have h3s : (3 : ℝ) ^ m' = (3 : ℝ) ^ (m' - k_c) * (3 : ℝ) ^ k_c := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have heq_t : ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * sd m' (zMidOfC c L z l₁) -
          sd k_c (zMidOfC c L z l₁) * ((3 : ℝ) ^ k_c / (zMidOfC c L z l₁ : ℝ)) =
          ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * (sd m' (zMidOfC c L z l₁) - (1 / (3 : ℝ) ^ (m' - k_c)) * sd k_c (zMidOfC c L z l₁)) := by
        rw [h3s]; field_simp [(by positivity : (3 : ℝ) ^ (m' - k_c) ≠ 0), hzp.ne']
      exact (congrArg abs heq_t).le.trans_eq (by dsimp only [term]; rw [abs_mul, abs_of_nonneg (by positivity)])
    calc _ ≤ ∑ m' ∈ Finset.Icc (k_c + 1) M, ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinsetC c B z hc3, term m' z l₁ :=
            (Finset.sum_le_sum htri).trans_eq Finset.sum_comm
      _ ≤ (M : ℝ) * (2 * (2 : ℝ) ^ tD_jump L * (C_osc * (k_c : ℝ) ^ (-(40 : ℝ)))) :=
            ((Finset.sum_le_sum herr_m).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
              (mul_le_mul_of_nonneg_right (by exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc (k_c + 1) M).card ≤ M)) (by positivity))
  have hkc_pow40 : (k_c : ℝ) ^ (-(40 : ℝ)) ≤ (201 : ℝ) ^ 40 * (L : ℝ) ^ (-(40 : ℝ)) := by
    have hLk : (L : ℝ) / 201 ≤ (k_c : ℝ) := (div_le_iff₀ (by norm_num)).mpr (by
      have h1 : (L : ℝ) ≤ 201 * (k_c : ℝ) := by exact_mod_cast hk_lt_L
      linarith)
    exact (Real.rpow_le_rpow_of_nonpos (by positivity) hLk (by norm_num)).trans_eq (by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num), neg_neg, mul_comm, ← Real.rpow_natCast (201 : ℝ) 40]; rfl)
  have hL_alg : (M : ℝ) * (2 * (2 : ℝ) ^ tD_jump L * (C_osc * (k_c : ℝ) ^ (-(40 : ℝ)))) ≤
      (8 ^ 21 * (201 : ℝ) ^ 40 * C_osc) * (L : ℝ)⁻¹ := by
    have hL20_40 : (L : ℝ) * ((L : ℝ) ^ 20 * (L : ℝ) ^ (-(40 : ℝ))) ≤ (L : ℝ)⁻¹ := by
      rw [show (L : ℝ) ^ 20 = (L : ℝ) ^ (20 : ℝ) from (Real.rpow_natCast _ 20).symm]
      conv_lhs => lhs; rw [show (L : ℝ) = (L : ℝ) ^ (1 : ℝ) from (Real.rpow_one _).symm]
      rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by have : 2 ^ 32 ≤ L := hL; exact_mod_cast (by omega : 1 ≤ L)) (by norm_num)
    calc _ ≤ (L : ℝ) * (2 * ((8 : ℝ) ^ 20 * (L : ℝ) ^ 20) * (C_osc * ((201 : ℝ) ^ 40 * (L : ℝ) ^ (-(40 : ℝ))))) :=
          mul_le_mul (by exact_mod_cast hM_le_L) (mul_le_mul (mul_le_mul_of_nonneg_left h2D_le (by norm_num))
            (mul_le_mul_of_nonneg_left hkc_pow40 hC_osc_pos.le) (by positivity) (by positivity)) (by positivity) hL_pos.le
      _ = (2 * (8 : ℝ) ^ 20 * (201 : ℝ) ^ 40 * C_osc) * ((L : ℝ) * ((L : ℝ) ^ 20 * (L : ℝ) ^ (-(40 : ℝ)))) := by ring
      _ ≤ (2 * (8 : ℝ) ^ 20 * (201 : ℝ) ^ 40 * C_osc) * (L : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hL20_40 (by positivity)
      _ ≤ ((8 : ℝ) ^ 21 * (201 : ℝ) ^ 40 * C_osc) * (L : ℝ)⁻¹ := by
          have : (2 : ℝ) * 8 ^ 20 ≤ 8 ^ 21 := by rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 8) 20]
          gcongr
  have hinvL := inv_L_le_log_pow_neg hx0; dsimp only at hinvL
  rw [show ∑ z ∈ Finset.Icc 0 B, |sumCoarseTC_dist c B a b L z hc3 / oddShellWeight Y α_stab -
      sumCoarseTC_osc c B a b L k_c z hc3 / oddShellWeight Y α_stab| =
      (∑ z ∈ Finset.Icc 0 B, |sumCoarseTC_dist c B a b L z hc3 - sumCoarseTC_osc c B a b L k_c z hc3|) / oddShellWeight Y α_stab
      by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by rw [← sub_div, abs_div, abs_of_pos hw_pos]]
  exact ((div_le_div₀ (by positivity) (hsum_z_bd.trans hL_alg) (by norm_num) hw_ge1).trans_eq (div_one _)).trans
    ((mul_le_mul_of_nonneg_left hinvL (by positivity)).trans_eq (by ring))

private lemma coarse_step5_explicit {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {x Y : ℝ} (hx : X₀_stab_c c ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    let B := ⌊x⌋₊; let L := Nat.log 2 B; let k_c := tk_coarse L; let a := ⌈Y⌉₊; let b := ⌈Y ^ α_stab⌉₊
    ∑ z ∈ Finset.Icc 0 B, |sumCoarseTC_osc c B a b L k_c z hc3 / oddShellWeight Y α_stab -
      sumCoarseTC_card c B a b z hc3 / oddShellWeight Y α_stab| ≤ 2000000000 * (Real.log x) ^ (-c_stab) := by
  intro B L k_c a b; have hx0 : X₀_stab ≤ x := le_trans (X₀_stab_le_X₀_stab_c c) hx
  have hf := two_pow_32_shell_facts hx0 hY_lo hY_hi; dsimp only at hf; obtain ⟨hc_L, hL, _, _⟩ := c_shell_log_facts hx
  have hw_pos : 0 < oddShellWeight Y α_stab := oddShellWeight_pos hf.2.2.1 (by have := hf.2.2.2.1; omega)
  have hw_ge := (oddShellWeight_shell_ge hx0 hY_lo hY_hi).1
  have hKc := sum_K_coarseC_le hc_odd hc3 hL hc_L
  let sd (u : ℕ) : ℝ := (have := neZero_three_pow k_c; syracIterDist k_c k_c ((mulOddCEquiv (c : ℤ) k_c (by omega)).symm (u : ZMod (3 ^ k_c)))) * ((3 : ℝ) ^ k_c / (u : ℝ))
  have hterm : ∀ z ∈ Finset.Icc 0 B, |sumCoarseTC_osc c B a b L k_c z hc3 - sumCoarseTC_card c B a b z hc3| ≤
      (6 * (tDelta_S L : ℝ) + 5) * K_coarseC c B z hc3 := fun z _ => by
    rw [show sumCoarseTC_osc c B a b L k_c z hc3 = ∑ l₁ ∈ GoodCoarseFinsetC c B z hc3, ((InteriorSteps a b (zMidOfC c L z l₁) L).card : ℝ) * sd (zMidOfC c L z l₁)
          by unfold sumCoarseTC_osc; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_const, nsmul_eq_mul],
        show sumCoarseTC_card c B a b z hc3 = ∑ l₁ ∈ GoodCoarseFinsetC c B z hc3, (Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3)) * sd (zMidOfC c L z l₁)
          by unfold sumCoarseTC_card K_coarseC; rw [Finset.mul_sum], ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [K_coarseC, Finset.mul_sum]
    refine Finset.sum_le_sum fun l₁ hl₁ => ?_
    have hsd : 0 ≤ sd (zMidOfC c L z l₁) := mul_nonneg (syracIterDist_nonneg _ _ _) (by positivity)
    rw [← sub_mul, abs_mul, abs_of_nonneg hsd]
    exact mul_le_mul_of_nonneg_right (interiorSteps_card_approx_odd_c hc_odd hc3 hx hY_lo hY_hi (mem_goodCoarseFinsetC_iff.mp hl₁).2) hsd
  have hnum : (6 * (tDelta_S L : ℝ) + 5) * (50 * (tt_log L : ℝ)) ≤ 3000 * ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) := by
    have htt := tt_log_ge_34 hL; have hsq : 1 ≤ tq_sqrt L := by have : 2 ^ 32 ≤ L := hL; dsimp [tq_sqrt]; exact Nat.le_sqrt.mpr (by omega)
    exact_mod_cast (by dsimp [tDelta_S]; nlinarith only [htt, hsq] : (6 * tDelta_S L + 5) * (50 * tt_log L) ≤ 3000 * (tt_log L ^ 2 * tq_sqrt L))
  have h4 : (4 : ℝ) ≤ X₀_stab := by dsimp [X₀_stab]; exact (by norm_num : (4 : ℝ) = 2 ^ (2 : ℝ)).trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  have hnn : 0 ≤ (Real.log x) ^ (-c_stab) := Real.rpow_nonneg (Real.log_pos (by linarith)).le _
  have htt2 := tt_log_sq_mul_tq_sqrt_div_le hx0; dsimp only at htt2
  rw [show ∑ z ∈ Finset.Icc 0 B, |sumCoarseTC_osc c B a b L k_c z hc3 / oddShellWeight Y α_stab - sumCoarseTC_card c B a b z hc3 / oddShellWeight Y α_stab| =
      (∑ z ∈ Finset.Icc 0 B, |sumCoarseTC_osc c B a b L k_c z hc3 - sumCoarseTC_card c B a b z hc3|) / oddShellWeight Y α_stab
      by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by rw [← sub_div, abs_div, abs_of_pos hw_pos]]
  calc _ ≤ ((6 * (tDelta_S L : ℝ) + 5) * ∑ z ∈ Finset.Icc 0 B, K_coarseC c B z hc3) / oddShellWeight Y α_stab :=
        div_le_div_of_nonneg_right (by rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm) hw_pos.le
    _ ≤ (3000 * ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ))) / ((1 / 400 : ℝ) * (L : ℝ)) :=
        div_le_div₀ (by positivity) ((mul_le_mul_of_nonneg_left hKc (by positivity)).trans hnum) (by positivity) hw_ge
    _ ≤ 1200000 * (1024 * (Real.log x) ^ (-c_stab)) := by
        rw [show (3000 * ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ))) / ((1 / 400 : ℝ) * (L : ℝ)) = 1200000 * (((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_left htt2 (by norm_num)
    _ ≤ 2000000000 * (Real.log x) ^ (-c_stab) := by linarith

private lemma coarse_step6_explicit {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {x Y : ℝ} (hx : X₀_stab_c c ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    let B := ⌊x⌋₊; let a := ⌈Y⌉₊; let b := ⌈Y ^ α_stab⌉₊
    ∑ z ∈ Finset.Icc 0 B, |sumCoarseTC_card c B a b z hc3 / oddShellWeight Y α_stab -
      (2 / Real.log (4 / 3)) * K_coarseC c B z hc3| ≤ 1200000 * (Real.log x) ^ (-c_stab) := by
  intro B a b; set L := Nat.log 2 B; have hx0 : X₀_stab ≤ x := le_trans (X₀_stab_le_X₀_stab_c c) hx
  have hf := two_pow_32_shell_facts hx0 hY_lo hY_hi; dsimp only at hf; obtain ⟨hc_L, hL, _, _⟩ := c_shell_log_facts hx
  have hY2 : 2 ≤ Y := hf.2.2.1; have hY_pos : 0 < Y := by linarith
  have hYa_pos : 0 < Y ^ α_stab := Real.rpow_pos_of_pos hY_pos _
  have hw_pos : 0 < oddShellWeight Y α_stab := oddShellWeight_pos hY2 (by have := hf.2.2.2.1; omega)
  have hw_ge := (oddShellWeight_shell_ge hx0 hY_lo hY_hi).1
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by have : 2 ^ 32 ≤ L := hL; omega)
  have hKc := sum_K_coarseC_le hc_odd hc3 hL hc_L
  have hc43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hc43_6 : (1 / 6 : ℝ) ≤ Real.log (4 / 3) := by
    have h := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ (4 / 3 : ℝ) ^ 3 by norm_num)
    rw [Real.log_pow] at h; linarith [Real.log_two_gt_d9]
  have hwb := oddShellWeight_bounds hY2 (by norm_num [α_stab]) hf.2.2.2.1
  have hba_diff : |Real.log ((b : ℝ) / (a : ℝ)) - 2 * oddShellWeight Y α_stab| ≤ 5 := by
    have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith [Nat.le_ceil Y]
    have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith [Nat.le_ceil (Y ^ α_stab)]
    have hlog_eq : Real.log (Y ^ α_stab / Y) = (α_stab - 1) * Real.log Y := by
      rw [Real.log_div hYa_pos.ne' hY_pos.ne', Real.log_rpow hY_pos]; ring
    have hhi : Real.log ((b : ℝ) / (a : ℝ)) ≤ (α_stab - 1) * Real.log Y + 1 / Y := by
      have hba_le : (b : ℝ) / (a : ℝ) ≤ (Y ^ α_stab / Y) * (1 + 1 / Y ^ α_stab) :=
        (div_le_div₀ (by positivity) (Nat.ceil_lt_add_one hYa_pos.le).le hY_pos (Nat.le_ceil Y)).trans_eq
          (by field_simp [hY_pos.ne', hYa_pos.ne'])
      have h1 := Real.log_le_log (div_pos hb_pos ha_pos) hba_le
      rw [Real.log_mul (div_pos hYa_pos hY_pos).ne' (by positivity), hlog_eq] at h1
      have hYa_ge : Y ≤ Y ^ α_stab := (Real.rpow_one Y).symm.le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab]))
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / Y ^ α_stab), one_div_le_one_div_of_le hY_pos hYa_ge]
    have hlo : (α_stab - 1) * Real.log Y - 1 / Y ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
      have h1 := Real.log_le_log (by positivity) ((by field_simp [hY_pos.ne'] : (Y ^ α_stab / Y) / (1 + 1 / Y) = Y ^ α_stab / (Y + 1)).trans_le
        (div_le_div₀ hb_pos.le (Nat.le_ceil _) ha_pos (Nat.ceil_lt_add_one hY_pos.le).le))
      rw [Real.log_div (div_pos hYa_pos hY_pos).ne' (by positivity), hlog_eq] at h1
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / Y)]
    have hinvY : 1 / Y ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hY2
    rw [abs_le]; constructor <;> linarith only [hlo, hhi, hinvY, show 4 / Y ≤ 2 by rw [show 4 / Y = 4 * (1 / Y) by ring]; linarith, hwb.1, hwb.2]
  have hcoeff : |Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3) / oddShellWeight Y α_stab - 2 / Real.log (4 / 3)| ≤ 12000 / (L : ℝ) := by
    rw [show Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3) / oddShellWeight Y α_stab - 2 / Real.log (4 / 3) =
      (Real.log ((b : ℝ) / (a : ℝ)) - 2 * oddShellWeight Y α_stab) / (Real.log (4 / 3) * oddShellWeight Y α_stab)
      by field_simp [hc43.ne', hw_pos.ne'], abs_div, abs_of_pos (mul_pos hc43 hw_pos)]
    have hden : (1 / 2400 : ℝ) * (L : ℝ) ≤ Real.log (4 / 3) * oddShellWeight Y α_stab := by
      calc (1 / 2400 : ℝ) * (L : ℝ) = (1 / 6) * ((1 / 400) * (L : ℝ)) := by ring
        _ ≤ Real.log (4 / 3) * oddShellWeight Y α_stab := mul_le_mul hc43_6 hw_ge (by positivity) hc43.le
    calc |Real.log ((b : ℝ) / (a : ℝ)) - 2 * oddShellWeight Y α_stab| / (Real.log (4 / 3) * oddShellWeight Y α_stab)
        ≤ 5 / ((1 / 2400 : ℝ) * (L : ℝ)) := div_le_div₀ (by norm_num) hba_diff (by positivity) hden
      _ = 12000 / (L : ℝ) := by ring
  have hsq : (1 : ℝ) ≤ (tq_sqrt L : ℝ) := by have : 2 ^ 32 ≤ L := hL; dsimp [tq_sqrt]; exact_mod_cast (Nat.le_sqrt.mpr (by omega) : 1 ≤ Nat.sqrt L)
  rw [show ∑ z ∈ Finset.Icc 0 B, |sumCoarseTC_card c B a b z hc3 / oddShellWeight Y α_stab - (2 / Real.log (4 / 3)) * K_coarseC c B z hc3| =
      |Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3) / oddShellWeight Y α_stab - 2 / Real.log (4 / 3)| * ∑ z ∈ Finset.Icc 0 B, K_coarseC c B z hc3
      by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by
          rw [show sumCoarseTC_card c B a b _ hc3 / oddShellWeight Y α_stab - (2 / Real.log (4 / 3)) * K_coarseC c B _ hc3 =
            (Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3) / oddShellWeight Y α_stab - 2 / Real.log (4 / 3)) * K_coarseC c B _ hc3
            by unfold sumCoarseTC_card; ring, abs_mul, abs_of_nonneg (K_coarseC_nonneg c B _ hc3)]]
  calc _ ≤ (12000 / (L : ℝ)) * (50 * (tt_log L : ℝ)) := mul_le_mul hcoeff hKc (Finset.sum_nonneg fun _ _ => K_coarseC_nonneg c B _ hc3) (by positivity)
    _ ≤ 600000 * ((tt_log L : ℝ) * (tq_sqrt L : ℝ) / (L : ℝ)) := by
        rw [show (12000 / (L : ℝ)) * (50 * (tt_log L : ℝ)) = 600000 * ((tt_log L : ℝ) / (L : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _) hsq) hL_pos.le) (by norm_num)
    _ ≤ 600000 * (2 * (Real.log x) ^ (-c_stab)) := mul_le_mul_of_nonneg_left (tt_log_mul_tq_sqrt_div_le hx0) (by norm_num)
    _ = _ := by ring

/-- Explicit unconditional `optTvDist` first-passage stabilisation at `α_stab = 51 / 50`, `c_stab = 1 / 8`. -/
theorem odd_c_first_passage_stabilization_explicit_uncond {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    ∃ C_tot : ℝ, 0 < C_tot ∧ 4 ≤ X₀_stab_c c ∧ ∀ x : ℝ, X₀_stab_c c ≤ x →
      passDistC c ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab) none ≤ C_tot * (Real.log x) ^ (-(1 / 8 : ℝ)) ∧
      optTvDist ⌊x⌋₊ (passDistC c ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab))
        (passDistC c ⌊x⌋₊ (oddShellPMF (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab)) ≤
        C_tot * (Real.log x) ^ (-(1 / 8 : ℝ)) := by
  obtain ⟨C_osc, hC_osc_pos, hosc⟩ := syracIterDist_fine_scale_osc_decay tao_twisted_proposition_1_17_uncond 40
  let C_some : ℝ := 2000000000 + 2 * (8 : ℝ) ^ 21 * (201 : ℝ) ^ 40 * C_osc + 1400000
  let C_tot : ℝ := 4000 + 2 * C_some
  have h4 : 4 ≤ X₀_stab_c c := le_trans (by dsimp [X₀_stab]; exact (by norm_num : (4 : ℝ) = 2 ^ (2 : ℝ)).trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))) (X₀_stab_le_X₀_stab_c c)
  have hsome : ∀ x Y : ℝ, X₀_stab_c c ≤ x → x ^ α_stab ≤ Y → Y ≤ x ^ (α_stab ^ 2) →
      ∑ z ∈ Finset.Icc 0 ⌊x⌋₊, |passDistC c ⌊x⌋₊ (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) -
        (2 / Real.log (4 / 3)) * K_coarseC c ⌊x⌋₊ z hc3| ≤ C_some * (Real.log x) ^ (-c_stab) := fun x Y hx hY_lo hY_hi => by
    set B := ⌊x⌋₊; set L := Nat.log 2 B; set k_c := tk_coarse L; set a := ⌈Y⌉₊; set b := ⌈Y ^ α_stab⌉₊
    have hlog_nn : 0 ≤ (Real.log x) ^ (-c_stab) := Real.rpow_nonneg (Real.log_pos (by linarith)).le _
    have h1 := sumCoarseC_step1_le hc_odd hc3 hx hY_lo hY_hi
    have h2 := sumCoarseC_step2_le hc_odd hc3 hx hY_lo hY_hi
    have h3 := sumCoarseC_step3_le hc_odd hc3 hx hY_lo hY_hi
    have h4s := coarse_step4_explicit hc_odd hc3 hC_osc_pos hosc hx hY_lo hY_hi
    have h5 := coarse_step5_explicit hc_odd hc3 hx hY_lo hY_hi
    have h6 := coarse_step6_explicit hc_odd hc3 hx hY_lo hY_hi
    have htri : ∀ z ∈ Finset.Icc 0 B,
        |passDistC c B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) - (2 / Real.log (4 / 3)) * K_coarseC c B z hc3| ≤
          |passDistC c B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) - sumCoarseTC_int c B a b L z hc3 / oddShellWeight Y α_stab| +
          |sumCoarseTC_int c B a b L z hc3 / oddShellWeight Y α_stab - sumCoarseTC_geom c B a b L z hc3 / oddShellWeight Y α_stab| +
          |sumCoarseTC_geom c B a b L z hc3 / oddShellWeight Y α_stab - sumCoarseTC_dist c B a b L z hc3 / oddShellWeight Y α_stab| +
          |sumCoarseTC_dist c B a b L z hc3 / oddShellWeight Y α_stab - sumCoarseTC_osc c B a b L k_c z hc3 / oddShellWeight Y α_stab| +
          |sumCoarseTC_osc c B a b L k_c z hc3 / oddShellWeight Y α_stab - sumCoarseTC_card c B a b z hc3 / oddShellWeight Y α_stab| +
          |sumCoarseTC_card c B a b z hc3 / oddShellWeight Y α_stab - (2 / Real.log (4 / 3)) * K_coarseC c B z hc3| := fun z _ => by
      have := abs_sub_le (passDistC c B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z)) (sumCoarseTC_int c B a b L z hc3 / oddShellWeight Y α_stab) ((2 / Real.log (4 / 3)) * K_coarseC c B z hc3)
      have := abs_sub_le (sumCoarseTC_int c B a b L z hc3 / oddShellWeight Y α_stab) (sumCoarseTC_geom c B a b L z hc3 / oddShellWeight Y α_stab) ((2 / Real.log (4 / 3)) * K_coarseC c B z hc3)
      have := abs_sub_le (sumCoarseTC_geom c B a b L z hc3 / oddShellWeight Y α_stab) (sumCoarseTC_dist c B a b L z hc3 / oddShellWeight Y α_stab) ((2 / Real.log (4 / 3)) * K_coarseC c B z hc3)
      have := abs_sub_le (sumCoarseTC_dist c B a b L z hc3 / oddShellWeight Y α_stab) (sumCoarseTC_osc c B a b L k_c z hc3 / oddShellWeight Y α_stab) ((2 / Real.log (4 / 3)) * K_coarseC c B z hc3)
      have := abs_sub_le (sumCoarseTC_osc c B a b L k_c z hc3 / oddShellWeight Y α_stab) (sumCoarseTC_card c B a b z hc3 / oddShellWeight Y α_stab) ((2 / Real.log (4 / 3)) * K_coarseC c B z hc3)
      linarith
    refine (Finset.sum_le_sum htri).trans ?_; simp only [Finset.sum_add_distrib]
    exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4s) h5) h6).trans
      (by have : (25 + 160000 : ℝ) + 1 + 1 + (8 : ℝ) ^ 21 * (201 : ℝ) ^ 40 * C_osc * 2 + 2000000000 + 1200000 ≤ C_some := by dsimp [C_some]; linarith
          nlinarith)
  refine ⟨C_tot, by positivity, h4, fun x hx => ?_⟩
  have hY1_hi : x ^ α_stab ≤ x ^ (α_stab ^ 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab])
  have hnone1 := passDistC_none_le_of_shell hc_odd hx le_rfl hY1_hi
  have hnone2 := passDistC_none_le_of_shell hc_odd hx hY1_hi le_rfl
  have hsome1 := hsome x (x ^ α_stab) hx le_rfl hY1_hi
  have hsome2 := hsome x (x ^ (α_stab ^ 2)) hx hY1_hi le_rfl
  have hlog_nn : 0 ≤ (Real.log x) ^ (-c_stab) := Real.rpow_nonneg (Real.log_pos (by linarith)).le _
  have hnone_diff : |passDistC c ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab) none -
      passDistC c ⌊x⌋₊ (oddShellPMF (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab) none| ≤ 4000 * (Real.log x) ^ (-c_stab) := by
    have hnn : ∀ Y : ℝ, 0 ≤ passDistC c ⌊x⌋₊ (oddShellPMF Y α_stab) (oddShell Y α_stab) none := fun Y =>
      Finset.sum_nonneg fun n _ => by split_ifs; exact oddShellPMF_nonneg Y α_stab n; exact le_rfl
    rw [abs_le]; constructor <;> linarith [hnn (x ^ α_stab), hnn (x ^ (α_stab ^ 2))]
  have hsome_diff : ∑ z ∈ Finset.Icc 0 ⌊x⌋₊, |passDistC c ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab) (some z) -
      passDistC c ⌊x⌋₊ (oddShellPMF (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab) (some z)| ≤ 2 * C_some * (Real.log x) ^ (-c_stab) := by
    calc _ ≤ ∑ z ∈ Finset.Icc 0 ⌊x⌋₊, (|passDistC c ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab) (some z) - (2 / Real.log (4 / 3)) * K_coarseC c ⌊x⌋₊ z hc3| +
            |passDistC c ⌊x⌋₊ (oddShellPMF (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab) (some z) - (2 / Real.log (4 / 3)) * K_coarseC c ⌊x⌋₊ z hc3|) :=
          Finset.sum_le_sum fun z _ => by
            have := abs_sub_le (passDistC c ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab) (some z))
              ((2 / Real.log (4 / 3)) * K_coarseC c ⌊x⌋₊ z hc3) (passDistC c ⌊x⌋₊ (oddShellPMF (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab) (some z))
            rw [abs_sub_comm ((2 / Real.log (4 / 3)) * K_coarseC c ⌊x⌋₊ z hc3)] at this; exact this
      _ ≤ 2 * C_some * (Real.log x) ^ (-c_stab) := by rw [Finset.sum_add_distrib]; linarith
  change _ ≤ C_tot * (Real.log x) ^ (-c_stab) ∧ optTvDist _ _ _ ≤ C_tot * (Real.log x) ^ (-c_stab)
  exact ⟨hnone1.trans (mul_le_mul_of_nonneg_right (by dsimp [C_tot]; linarith) hlog_nn), by unfold optTvDist; dsimp [C_tot]; linarith⟩

/-! ## 4. Unconditional One-Step Recursion at `c_s = 1 / 8` & Multi-Step Iteration -/

/-- **Unconditional `0`-Axiom One-Step Log-Window Recursion at `c_s = 1 / 8` (`5x` Nashida/Mazur).** -/
theorem odd_c_unconditional_one_step_log_window_recursion {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    ∃ (Cs Xs : ℝ), 0 < Cs ∧ 4 ≤ Xs ∧ ∀ x : ℝ, Xs ≤ x → ∀ N0 : ℕ, 1 ≤ N0 → (N0 : ℝ) ≤ x →
      pWinC c N0 (x ^ (α_stab ^ 2)) ≤ pWinC c N0 (x ^ α_stab) + Cs * (Real.log x) ^ (-(1 / 8 : ℝ)) := by
  obtain ⟨C_tot, hC_pos, h4, hstab⟩ := odd_c_first_passage_stabilization_explicit_uncond hc_odd hc3
  refine ⟨C_tot, X₀_stab_c c, hC_pos, h4, fun x hx N0 _hN0 hN0x => ?_⟩
  set B := ⌊x⌋₊; have hNB : N0 ≤ B := Nat.le_floor hN0x
  have hY2 := pWinC_passOptC_identity c N0 B hNB (x ^ (α_stab ^ 2))
  have hY1 := pWinC_passOptC_identity c N0 B hNB (x ^ α_stab)
  let P₁ := passDistC c B (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab)
  let P₂ := passDistC c B (oddShellPMF (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab)
  let bad : ℕ → Prop := fun z => ∀ t : ℕ, N0 < (syrOddStepC c)^[t] z
  have hsum_diff : (∑ z ∈ Finset.Icc 0 B, if bad z then P₂ (some z) else 0) -
      (∑ z ∈ Finset.Icc 0 B, if bad z then P₁ (some z) else 0) ≤ ∑ z ∈ Finset.Icc 0 B, |P₁ (some z) - P₂ (some z)| := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun z _ => ?_
    by_cases hbz : bad z
    · simp only [hbz, ↓reduceIte]; rw [abs_sub_comm]; exact le_abs_self _
    · simp only [hbz, ↓reduceIte, sub_self]; exact abs_nonneg _
  have hnone_diff : P₂ none - P₁ none ≤ |P₁ none - P₂ none| := by rw [abs_sub_comm]; exact le_abs_self _
  have htv := (hstab x hx).2; unfold optTvDist at htv; linarith

/-- Exact `α_stab`-power decomposition analogous to Nashida's `represent_alpha`. -/
theorem represent_alpha_stab (X1 y : ℝ) (hX1 : 1 < X1) (hy : X1 ^ α_stab ≤ y) :
    ∃ (J : ℕ) (x1 : ℝ), X1 ≤ x1 ∧ x1 < X1 ^ α_stab ∧ y = x1 ^ (α_stab ^ (J + 1)) := by
  have hX1pos : 0 < X1 := by linarith
  have hlogX1 : 0 < Real.log X1 := Real.log_pos hX1
  have ha : 0 < α_stab := by norm_num [α_stab]
  have ha1 : 1 < α_stab := by norm_num [α_stab]
  have hypos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hX1pos _) hy
  have hlogX1y : α_stab ≤ Real.log y / Real.log X1 := by
    rw [le_div_iff₀ hlogX1]; have := Real.log_le_log (Real.rpow_pos_of_pos hX1pos _) hy; rwa [Real.log_rpow hX1pos] at this
  have hqpos : 0 < Real.log y / Real.log X1 + 1 := by linarith
  have hex : ∃ n : ℕ, Real.log y / Real.log X1 < α_stab ^ (n + 1) := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hqpos) (inv_lt_one_of_one_lt₀ ha1); rw [inv_pow] at hn
    exact ⟨n, by rw [pow_succ]; nlinarith [(inv_lt_inv₀ (pow_pos ha n) hqpos).mp hn, pow_nonneg ha.le n]⟩
  let n0 := Nat.find hex; have hn0 := Nat.find_spec hex
  have hn0_pos : 1 ≤ n0 := by
    by_contra h0; have hs : Real.log y / Real.log X1 < α_stab ^ (0 + 1) := by rwa [show Nat.find hex = 0 by omega] at hn0
    rw [zero_add, pow_one] at hs; linarith
  let J := n0 - 1; have hJ_succ : J + 1 = n0 := by omega
  have hlo : α_stab ^ (J + 1) ≤ Real.log y / Real.log X1 := by
    have := not_lt.mp (Nat.find_min hex (show n0 - 1 < n0 by omega)); rwa [show n0 - 1 + 1 = J + 1 by omega] at this
  have hhi : Real.log y / Real.log X1 < α_stab ^ (J + 2) := by rwa [show J + 2 = n0 + 1 by omega]
  set x1 : ℝ := y ^ (α_stab ^ (J + 1))⁻¹; have hpow : 0 < α_stab ^ (J + 1) := pow_pos ha _
  refine ⟨J, x1, ?_, ?_, by dsimp only [x1]; rw [← Real.rpow_mul hypos.le, inv_mul_cancel₀ hpow.ne', Real.rpow_one]⟩
  · rw [← Real.exp_log hX1pos]; dsimp only [x1]; rw [Real.rpow_def_of_pos hypos]; apply Real.exp_le_exp.mpr
    rw [le_div_iff₀ hlogX1] at hlo
    exact (by field_simp : Real.log X1 = (α_stab ^ (J + 1) * Real.log X1) * (α_stab ^ (J + 1))⁻¹).trans_le (mul_le_mul_of_nonneg_right hlo (by positivity))
  · rw [Real.rpow_def_of_pos hX1pos]; dsimp only [x1]; rw [Real.rpow_def_of_pos hypos]; apply Real.exp_lt_exp.mpr
    rw [div_lt_iff₀ hlogX1] at hhi
    exact (mul_lt_mul_of_pos_right (hhi.trans_eq (by rw [pow_succ]; ring) : Real.log y < α_stab ^ (J + 1) * (Real.log X1 * α_stab)) (inv_pos.mpr hpow)).trans_eq (by field_simp)

/-- **Unconditional Multi-Step Iterated Window Bound (`c_s = 1 / 8`).** -/
theorem odd_c_unconditional_iterated_window_bound {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    ∃ (Cs Xs : ℝ), 0 < Cs ∧ 4 ≤ Xs ∧ let K1 : ℝ := 2 * Cs / (1 - α_stab ^ (-(1 / 8 : ℝ)))
      0 < K1 ∧ ∀ (N0 : ℕ), 1 ≤ N0 → ∀ (v : ℝ), 0 < v → max Y_dom_stab Xs ≤ Real.exp v →
        (N0 : ℝ) ≤ Real.exp v → ∀ (y : ℝ), (Real.exp v) ^ α_stab ≤ y →
          ∃ x1 : ℝ, Real.exp v ≤ x1 ∧ x1 < (Real.exp v) ^ α_stab ∧
            pWinC c N0 y ≤ pWinC c N0 (x1 ^ α_stab) + K1 * (Real.log x1) ^ (-(1 / 8 : ℝ)) ∧
            pWinC c N0 y ≤ pWinC c N0 (x1 ^ α_stab) + K1 * v ^ (-(1 / 8 : ℝ)) ∧
            ∀ B : ℝ, (∀ ℓ ∈ Finset.Icc (Nat.log 2 ⌈x1 ^ α_stab⌉₊) (Nat.log 2 ⌈(x1 ^ α_stab) ^ α_stab⌉₊),
              eC c N0 (ℓ + 1) ≤ B) → pWinC c N0 y ≤ C_dom_stab * B + K1 * v ^ (-(1 / 8 : ℝ)) := by
  obtain ⟨Cs, Xs, hCs, hXs4, hstep⟩ := odd_c_unconditional_one_step_log_window_recursion hc_odd hc3
  have ha : 0 < α_stab := by norm_num [α_stab]
  have ha1 : 1 < α_stab := by norm_num [α_stab]
  set r : ℝ := α_stab ^ (-(1 / 8 : ℝ)); have hr0 : 0 < r := Real.rpow_pos_of_pos ha _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg ha1 (by norm_num)
  let K1 : ℝ := 2 * Cs / (1 - r); have hK1 : 0 < K1 := div_pos (by linarith) (by linarith)
  refine ⟨Cs, Xs, hCs, hXs4, hK1, fun N0 hN0 v hv hmax hN0v y hy => ?_⟩
  have hX1 : 1 < Real.exp v := Real.one_lt_exp_iff.mpr hv
  obtain ⟨J, x1, hx1lo, hx1hi, hyx⟩ := represent_alpha_stab (Real.exp v) y hX1 hy
  have hx1_gt1 : 1 < x1 := lt_of_lt_of_le hX1 hx1lo; have hx1_pos : 0 < x1 := by linarith
  have hiter : ∀ k : ℕ, pWinC c N0 (x1 ^ (α_stab ^ (k + 1))) ≤
      pWinC c N0 (x1 ^ α_stab) + ∑ j ∈ Finset.range k, Cs * (Real.log (x1 ^ (α_stab ^ j))) ^ (-(1 / 8 : ℝ)) :=
    fun k => by induction k with
      | zero => simp
      | succ k ih =>
        set xk := x1 ^ (α_stab ^ k)
        have hxk : x1 ≤ xk := by simpa using Real.rpow_le_rpow_of_exponent_le hx1_gt1.le (one_le_pow₀ ha1.le (n := k))
        have hst := hstep xk ((le_trans (le_max_right Y_dom_stab Xs) (hmax.trans hx1lo)).trans hxk) N0 hN0 ((hN0v.trans hx1lo).trans hxk)
        rw [show xk ^ α_stab = x1 ^ (α_stab ^ (k + 1)) by dsimp only [xk]; rw [← Real.rpow_mul hx1_pos.le, pow_succ],
            show xk ^ (α_stab ^ 2) = x1 ^ (α_stab ^ (k + 2)) by dsimp only [xk]; rw [← Real.rpow_mul hx1_pos.le, pow_add]] at hst
        rw [Finset.sum_range_succ]; linarith
  have hlx1 : 0 < Real.log x1 := Real.log_pos hx1_gt1
  have hsum_err : ∑ j ∈ Finset.range J, Cs * (Real.log (x1 ^ (α_stab ^ j))) ^ (-(1 / 8 : ℝ)) ≤ K1 * (Real.log x1) ^ (-(1 / 8 : ℝ)) := by
    have hterm : ∀ j : ℕ, (Real.log (x1 ^ (α_stab ^ j))) ^ (-(1 / 8 : ℝ)) = (Real.log x1) ^ (-(1 / 8 : ℝ)) * r ^ j := fun j => by
      rw [Real.log_rpow hx1_pos, Real.mul_rpow (pow_nonneg ha.le j) hlx1.le, mul_comm]; congr 1
      dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, mul_comm (j : ℝ), Real.rpow_mul ha.le, Real.rpow_natCast]
    have hgeom : ∑ j ∈ Finset.range J, r ^ j ≤ 1 / (1 - r) := by
      rw [geom_sum_eq hr1.ne, show (r ^ J - 1) / (r - 1) = (1 - r ^ J) / (1 - r) by rw [← neg_div_neg_eq]; ring_nf]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0.le J]) (by linarith)
    calc _ = Cs * (Real.log x1) ^ (-(1 / 8 : ℝ)) * ∑ j ∈ Finset.range J, r ^ j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [hterm j]; ring
      _ ≤ Cs * (Real.log x1) ^ (-(1 / 8 : ℝ)) * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom (mul_nonneg hCs.le (Real.rpow_nonneg hlx1.le _))
      _ ≤ K1 * (Real.log x1) ^ (-(1 / 8 : ℝ)) := by
          dsimp only [K1]; have hbase : 0 ≤ Cs * (Real.log x1) ^ (-(1 / 8 : ℝ)) / (1 - r) := div_nonneg (mul_nonneg hCs.le (Real.rpow_nonneg hlx1.le _)) (by linarith)
          linarith [show Cs * (Real.log x1) ^ (-(1 / 8 : ℝ)) * (1 / (1 - r)) = Cs * (Real.log x1) ^ (-(1 / 8 : ℝ)) / (1 - r) by ring,
            show 2 * Cs / (1 - r) * (Real.log x1) ^ (-(1 / 8 : ℝ)) = 2 * (Cs * (Real.log x1) ^ (-(1 / 8 : ℝ)) / (1 - r)) by ring]
  have hbound_lx1 : pWinC c N0 y ≤ pWinC c N0 (x1 ^ α_stab) + K1 * (Real.log x1) ^ (-(1 / 8 : ℝ)) := by
    rw [hyx]; exact (hiter J).trans (add_le_add le_rfl hsum_err)
  have hbound_v : pWinC c N0 y ≤ pWinC c N0 (x1 ^ α_stab) + K1 * v ^ (-(1 / 8 : ℝ)) :=
    hbound_lx1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hv (by rw [← Real.log_exp v]; exact Real.log_le_log (Real.exp_pos v) hx1lo) (by norm_num)) hK1.le))
  refine ⟨x1, hx1lo, hx1hi, hbound_lx1, hbound_v, fun B hB =>
    hbound_v.trans (add_le_add (pWinC_le_dyadic_blocks hc_odd N0 hN0 (x1 ^ α_stab)
      (le_trans (le_max_left Y_dom_stab Xs) (hmax.trans (hx1lo.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hx1_gt1.le ha1.le)))) B hB) le_rfl)⟩

/-! ## 5. Non-Vacuity, Foil Witnesses, & Bundled Principal Declaration (`PT #328`) -/

theorem pt328_nonvacuity_and_foil_witnesses :
    ((1 : ℕ) % 2 = 1 ∧ (1 : ℕ) % 3 ≠ 0) ∧
    (∃ Cs Xs : ℝ, 0 < Cs ∧ 4 ≤ Xs ∧ pWinC 1 1 (Xs ^ (α_stab ^ 2)) ≤ pWinC 1 1 (Xs ^ α_stab) + Cs * (Real.log Xs) ^ (-(1 / 8 : ℝ))) ∧
    (collatzOrbitMinC 5 19 = 19 ∧ collatzOrbitMinC 5 23 = 23 ∧ passOptC 5 19 19 = some 19 ∧ passOptC 5 19 23 = none ∧ passOptC 5 23 23 = some 23) ∧
    (c_stab = 1 / 8 ∧ 5 * (1 / 40 : ℝ) = c_stab ∧ (1 / 40 : ℝ) < c_stab) ∧
    (∀ n : ℕ, collatzStep n = if n % 2 = 0 then n / 2 else 3 * n + 1) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  obtain ⟨Cs, Xs, hCs, hXs4, hrec⟩ := odd_c_unconditional_one_step_log_window_recursion (c := 1) (by decide) (by decide)
  have ht := passOptC_five_trap_witnesses
  exact ⟨⟨by decide, by decide⟩, ⟨Cs, Xs, hCs, hXs4, hrec Xs le_rfl 1 le_rfl (by push_cast; linarith)⟩,
    ⟨collatzOrbitMinC_five_nineteen, collatzOrbitMinC_five_twentythree, ht.2.1, ht.2.2.1, ht.2.2.2⟩,
    ⟨by norm_num [c_stab], by norm_num [c_stab], by norm_num [c_stab]⟩, fun _ => rfl, ⟨false, rfl⟩⟩

/-- **Principal Declaration (`PT #328`, Unconditional Lever 1 Part 1):** `0`-axiom odd-`c` dyadic-block
dominance (`Y_dom = 2^500`, `C_dom = 16`), one-step log-window recursion at `c_s = 1 / 8` (`5x`
Nashida/Mazur's `1 / 40`), and multi-step iterated window bound for all odd `c ≥ 1` with `3 ∤ c`. -/
theorem odd_c_unconditional_one_step_recursion_core :
    (∀ {c : ℕ}, c % 2 = 1 → ∀ N0 : ℕ, 1 ≤ N0 → ∀ y : ℝ, Y_dom_stab ≤ y → ∀ B : ℝ,
      (∀ ℓ ∈ Finset.Icc (Nat.log 2 ⌈y⌉₊) (Nat.log 2 ⌈y ^ α_stab⌉₊), eC c N0 (ℓ + 1) ≤ B) →
      pWinC c N0 y ≤ C_dom_stab * B) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
      ∃ (Cs Xs : ℝ), 0 < Cs ∧ 4 ≤ Xs ∧ ∀ x : ℝ, Xs ≤ x → ∀ N0 : ℕ, 1 ≤ N0 → (N0 : ℝ) ≤ x →
        pWinC c N0 (x ^ (α_stab ^ 2)) ≤ pWinC c N0 (x ^ α_stab) + Cs * (Real.log x) ^ (-(1 / 8 : ℝ))) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
      ∃ (Cs Xs : ℝ), 0 < Cs ∧ 4 ≤ Xs ∧ let K1 : ℝ := 2 * Cs / (1 - α_stab ^ (-(1 / 8 : ℝ)))
        0 < K1 ∧ ∀ (N0 : ℕ), 1 ≤ N0 → ∀ (v : ℝ), 0 < v → max Y_dom_stab Xs ≤ Real.exp v →
          (N0 : ℝ) ≤ Real.exp v → ∀ (y : ℝ), (Real.exp v) ^ α_stab ≤ y →
            ∃ x1 : ℝ, Real.exp v ≤ x1 ∧ x1 < (Real.exp v) ^ α_stab ∧
              pWinC c N0 y ≤ pWinC c N0 (x1 ^ α_stab) + K1 * (Real.log x1) ^ (-(1 / 8 : ℝ)) ∧
              pWinC c N0 y ≤ pWinC c N0 (x1 ^ α_stab) + K1 * v ^ (-(1 / 8 : ℝ)) ∧
              ∀ B : ℝ, (∀ ℓ ∈ Finset.Icc (Nat.log 2 ⌈x1 ^ α_stab⌉₊) (Nat.log 2 ⌈(x1 ^ α_stab) ^ α_stab⌉₊),
                eC c N0 (ℓ + 1) ≤ B) → pWinC c N0 y ≤ C_dom_stab * B + K1 * v ^ (-(1 / 8 : ℝ))) ∧
    ((1 : ℕ) % 2 = 1 ∧ (1 : ℕ) % 3 ≠ 0 ∧ collatzOrbitMinC 5 19 = 19 ∧ collatzOrbitMinC 5 23 = 23 ∧
      passOptC 5 19 23 = none ∧ c_stab = 1 / 8 ∧ 5 * (1 / 40 : ℝ) = c_stab) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  have hw := pt328_nonvacuity_and_foil_witnesses
  exact ⟨fun hc N0 hN0 y hy B hB => pWinC_le_dyadic_blocks hc N0 hN0 y hy B hB,
    fun hc hc3 => odd_c_unconditional_one_step_log_window_recursion hc hc3,
    fun hc hc3 => odd_c_unconditional_iterated_window_bound hc hc3,
    ⟨hw.1.1, hw.1.2, hw.2.2.1.1, hw.2.2.1.2.1, hw.2.2.1.2.2.2.1, hw.2.2.2.1.1, hw.2.2.2.1.2.1⟩,
    hw.2.2.2.2.2⟩

end
end PostTaoBridge.OddCUnconditionalOneStepRecursionCore

/- APAF Bioinformatics | OddCUnconditionalOneStepRecursionCore.lean | Approved | 2026-12-30 -/
