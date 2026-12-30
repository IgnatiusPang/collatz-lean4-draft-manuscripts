/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import PostTaoBridge.OddCSharpCramerFixedBarrierCore
import PostTaoBridge.OddCUnconditionalOneStepRecursionCore
import PostTaoBridge.OddCUnconditionalTopTransferCore

/-!
# Odd-`c` Unconditional Tier 1 Fixed-Barrier Headline Core (`PT #331`, Wave 104)

Zero-`delta` two-piece stitching engine, even-to-odd `Finset.Icc 1 X` reduction, small-`(N0, X)`
absorption into a uniform constant `K > 0`, pure-kernel Nashida `r8` exponent comparisons,
literal standard `collatzStep` headline bounds, and non-vacuity / foil witnesses.

Discharges `TopTransferBoundC` unconditionally via `PostTaoBridge.OddCUnconditionalTopTransferCore`
(`PT #330`) with zero custom axioms, zero `sorryAx`, zero `native_decide`, and zero `MeasureTheory`,
while retaining the parameterised `TopTransferBoundC` and `*_of_top_transfer` theorems publicly.

## Main Constants
- `cPrimeNashida := fbFixedRate / (160 * Real.log 2)` (`≈ 3.506140e-6`, Nashida `r8` baseline).
- `cPrimeTier1Rational := (1 / 200 : ℝ)` (`= 0.005`, `> 1,426x` Nashida).
- `cPrimeTier1Concrete := (1 / 9 : ℝ) * (cBSharpConcrete / Real.log 2)` (`≈ 0.00528988`, `> 1,508x`).
- `cPrimeTier1Limit := (1 / 9 : ℝ) * cramerPowerSavingCeiling` (`≈ 0.00556050`, `> 1,585x`).

## External Attribution
- Hiroyuki Nashida (`doi:10.5281/zenodo.22986670`, `doi:10.5281/zenodo.22986677`, tag `r8`).
- Idris Ali Shaik (`SSRN 7290240`, `aiXiv:2610.02411`, `FirstPassageLinearTransport`).
- Lech Mazur (`aiXiv:2609.01706`, ProofAtlas / `Erdos1135`).
- Jaan Allikvere (`doi:10.5281/zenodo.21499244`).
- Naoufal El Jaouhari (`doi:10.5281/zenodo.23377671`, `doi:10.5281/zenodo.24143728`).
- Terence Tao (`arXiv:1909.03562`).

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
-/

namespace PostTaoBridge.OddCTier1FixedBarrierHeadlineCore

open Filter Real
open scoped BigOperators Classical
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCCeilingAndEscapeBridgeBase
open PostTaoBridge.OddCShaikParityAndAffineBase
open PostTaoBridge.OddCFirstPassageChernoffAndParamsBase
open PostTaoBridge.OddCFirstPassageStabilizationMainCore
open PostTaoBridge.OddCShaikFixedBarrierCore
open PostTaoBridge.OddCShaikMazurTwoPieceStitchCore
open PostTaoBridge.OddCSharpCramerFixedBarrierCore
open PostTaoBridge.OddCUnconditionalOneStepRecursionCore
open PostTaoBridge.OddCUnconditionalTopTransferCore

noncomputable section

/-! ## 1. Headline Constants & Pure-Kernel Nashida `r8` Comparisons -/

/-- Nashida `r8` baseline power-saving exponent `fbFixedRate / (160 * ln 2)` (`≈ 3.506140e-6`). -/
def cPrimeNashida : ℝ := fbFixedRate / (160 * Real.log 2)

/-- Explicit rational Tier 1 exponent `1 / 200 = 0.005` (`> 1,426x` Nashida). -/
def cPrimeTier1Rational : ℝ := 1 / 200

/-- Concrete Tier 1 exponent `(1 / 9) * (33 / 1000 / ln 2)` (`≈ 0.00528988`, `> 1,508x` Nashida). -/
def cPrimeTier1Concrete : ℝ := (1 / 9 : ℝ) * (cBSharpConcrete / Real.log 2)

/-- Asymptotic Tier 1 limit `(1 / 9) * (1 - h_2(1 / log_2 3))` (`≈ 0.00556050`, `> 1,585x` Nashida). -/
def cPrimeTier1Limit : ℝ := (1 / 9 : ℝ) * cramerPowerSavingCeiling

theorem cPrimeNashida_eq_full_e2 : cPrimeNashida = c_prime_full_e2 :=
  c_prime_full_e2_eq.symm

theorem cPrimeNashida_pos : 0 < cPrimeNashida := by
  rw [cPrimeNashida_eq_full_e2]; exact c_prime_full_e2_pos

theorem cPrimeTier1Rational_pos : 0 < cPrimeTier1Rational := by
  unfold cPrimeTier1Rational; norm_num

theorem cPrimeTier1Concrete_eq : cPrimeTier1Concrete = 33 / (9000 * Real.log 2) := by
  unfold cPrimeTier1Concrete cBSharpConcrete; ring

theorem cPrimeTier1Concrete_pos : 0 < cPrimeTier1Concrete := by
  rw [cPrimeTier1Concrete_eq]
  exact div_pos (by norm_num) (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

theorem cPrimeTier1Limit_pos : 0 < cPrimeTier1Limit :=
  mul_pos (by norm_num) cramerPowerSavingCeiling_pos

theorem cPrimeTier1Concrete_lt_limit : cPrimeTier1Concrete < cPrimeTier1Limit := by
  unfold cPrimeTier1Concrete cPrimeTier1Limit cramerPowerSavingCeiling
  exact mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_right cBSharpConcrete_lt_cramerFixedBarrierCeiling (Real.log_pos (by norm_num)))
    (by norm_num)

theorem cPrimeTier1Limit_lt_one : cPrimeTier1Limit < 1 := by
  unfold cPrimeTier1Limit; linarith [cramerPowerSavingCeiling_lt_one]

/-- Pure-kernel rational comparison:
`1400 * cPrimeNashida < 1 / 200 < cPrimeTier1Concrete` and `1500 * cPrimeNashida < cPrimeTier1Concrete`. -/
theorem nashida_tier1_exponent_comparisons :
    1400 * cPrimeNashida < cPrimeTier1Rational ∧
    cPrimeTier1Rational < cPrimeTier1Concrete ∧
    1500 * cPrimeNashida < cPrimeTier1Concrete := by
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2_lo : (693147180 / 1000000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < (693147181 / 1000000000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hfb_le : fbFixedRate ≤ 9 / 23068 := by
    have hmin : fbFixedRate ≤ fbRate / 2 := min_le_left _ _
    linarith [fbRate_le_nine_div_11534]
  have h1400 : 1400 * cPrimeNashida < cPrimeTier1Rational := by
    unfold cPrimeNashida cPrimeTier1Rational
    rw [mul_div_assoc', div_lt_div_iff₀ (mul_pos (by norm_num) hl2_pos) (by norm_num)]
    nlinarith [hfb_le, hl2_lo]
  have hmid : cPrimeTier1Rational < cPrimeTier1Concrete := by
    rw [cPrimeTier1Concrete_eq]; unfold cPrimeTier1Rational
    rw [div_lt_div_iff₀ (by norm_num) (mul_pos (by norm_num) hl2_pos)]
    linarith [hl2_hi]
  have h1500 : 1500 * cPrimeNashida < cPrimeTier1Concrete := by
    unfold cPrimeNashida; rw [cPrimeTier1Concrete_eq]
    rw [mul_div_assoc', div_lt_div_iff₀ (mul_pos (by norm_num) hl2_pos) (mul_pos (by norm_num) hl2_pos)]
    nlinarith [hfb_le, hl2_pos]
  exact ⟨h1400, hmid, h1500⟩

/-! ## 2. Zero-`delta` Fixed-Barrier Linear Bound & Even-to-Odd Reduction -/

/-- Fixed-barrier linear-in-`M` bound without Nashida's `(L + 1)` loss factor (`PT #327` shape). -/
abbrev FixedBarrierLinearC (c : ℕ) (C rate : ℝ) (L0 : ℕ) : Prop :=
  ∀ L M : ℕ, L0 ≤ L → L ≤ M →
    (((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
        (fun n => ∀ k : ℕ, 2 ^ L ≤ (collatzShortcutC c)^[k] n)).card : ℝ)
      ≤ C * 2 ^ M * ((M : ℝ) + 1) * Real.exp (-(rate * L))

/-- Top-transfer inequality shape discharged unconditionally by `PT #330`. -/
def TopTransferBoundC (c : ℕ) (X_t C_t C_m : ℝ) : Prop :=
  2 ≤ X_t ∧ 0 < C_t ∧ 0 < C_m ∧
  ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, X_t ≤ (X : ℝ) →
    oddSyracuseBadRatioC c N0 (X : ℝ) ≤
      2 * (X : ℝ) ^ (-(1 / 51 : ℝ)) +
      C_t * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) +
      C_m * pWinC c N0 ((X : ℝ) ^ (1 / α_stab))

private lemma shell_exc_linear_le_c {c : ℕ} {C rate : ℝ} (hC : 0 < C) {L0 : ℕ}
    (hB : FixedBarrierLinearC c C rate L0) (N0 : ℕ) (hN0 : 1 ≤ N0)
    (hL : L0 ≤ Nat.log 2 N0) (M : ℕ) :
    (((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter (ExcShortcutC c N0)).card : ℝ) ≤
      C * 2 ^ M * ((M : ℝ) + 1) * Real.exp (-(rate * (Nat.log 2 N0 : ℝ))) := by
  set L := Nat.log 2 N0
  have hpowL : 2 ^ L ≤ N0 := Nat.pow_log_le_self 2 (by omega)
  by_cases hML : L ≤ M
  · exact (Nat.cast_le.mpr <| Finset.card_le_card
      (s := (Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter (ExcShortcutC c N0))
      (t := (Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
        (fun n => ∀ k : ℕ, 2 ^ L ≤ (collatzShortcutC c)^[k] n))
      fun n hn => by
        rw [Finset.mem_filter] at hn ⊢
        exact ⟨hn.1, fun k => hpowL.trans (hn.2 k).le⟩).trans (hB L M hL hML)
  · push Not at hML
    rw [Finset.filter_eq_empty_iff.mpr fun n hn hx => by
      have h1 : 2 ^ (M + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hML
      have h0 := hx 0; simp at h0
      have h2 := (Finset.mem_Ico.mp hn).2; omega]
    simp; positivity

/-- Dyadic cumulative density bound `eC c N0 M ≤ C * M * exp (-(rate * log_2 N0))` (no `(L + 1)` loss). -/
theorem e_fixed_linear_c {c : ℕ} {C rate : ℝ} (hC : 0 < C) {L0 : ℕ}
    (hB : FixedBarrierLinearC c C rate L0) (N0 : ℕ) (hN0 : 1 ≤ N0)
    (hL : L0 ≤ Nat.log 2 N0) (M : ℕ) :
    eC c N0 M ≤ C * (M : ℝ) * Real.exp (-(rate * (Nat.log 2 N0 : ℝ))) := by
  set L := Nat.log 2 N0
  set D : ℝ := C * Real.exp (-(rate * (L : ℝ)))
  have hD0 : 0 ≤ D := by positivity
  have key : ∀ m : ℕ, (EC c N0 (2 ^ m) : ℝ) ≤ D * (m : ℝ) * (2 : ℝ) ^ m := fun m => by
    induction m with
    | zero =>
      rw [show EC c N0 (2 ^ 0) = 0 from Finset.card_eq_zero.mpr
        (Finset.filter_eq_empty_iff.mpr fun n hn hx => by
          have := Finset.mem_range.mp hn; have h0 := hx 0; simp at h0; omega)]
      simp
    | succ m ih =>
      have hsplit : EC c N0 (2 ^ (m + 1)) ≤ EC c N0 (2 ^ m) +
          ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (ExcShortcutC c N0)).card := by
        unfold EC
        rw [show Finset.range (2 ^ (m + 1)) = Finset.range (2 ^ m) ∪ Finset.Ico (2 ^ m) (2 ^ (m + 1)) by
          rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
            Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.pow_le_pow_right (by norm_num) (by omega))],
          Finset.filter_union]
        exact Finset.card_union_le _ _
      have hs' : (EC c N0 (2 ^ (m + 1)) : ℝ) ≤ (EC c N0 (2 ^ m) : ℝ) +
          (((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (ExcShortcutC c N0)).card : ℝ) := by
        exact_mod_cast hsplit
      have hsh := (shell_exc_linear_le_c hC hB N0 hN0 hL m).trans_eq
        (by dsimp only [D]; ring : _ = D * ((m : ℝ) + 1) * (2 : ℝ) ^ m)
      push_cast
      rw [show (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m by ring]
      nlinarith [show (0 : ℝ) ≤ D * (2 : ℝ) ^ m by positivity]
  unfold eC; rw [div_le_iff₀ (by positivity)]
  exact (key M).trans_eq (by dsimp only [D]; ring)

theorem log_ceil_rpow_le {y : ℝ} (hy2 : 2 ≤ y) :
    (Nat.log 2 ⌈y ^ α_stab⌉₊ : ℝ) ≤ α_stab * Real.logb 2 y + 1 := by
  have hy_pos : 0 < y := by linarith
  have hya_pos : 0 < y ^ α_stab := Real.rpow_pos_of_pos hy_pos α_stab
  have hya_ge1 : 1 ≤ y ^ α_stab := Real.one_le_rpow (by linarith) (by norm_num [α_stab])
  have hc_ne : ⌈y ^ α_stab⌉₊ ≠ 0 := (Nat.ceil_pos.mpr hya_pos).ne'
  have h1 : (2 : ℝ) ^ Nat.log 2 ⌈y ^ α_stab⌉₊ ≤ (⌈y ^ α_stab⌉₊ : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hc_ne
  have h2 : (⌈y ^ α_stab⌉₊ : ℝ) ≤ 2 * y ^ α_stab := by
    linarith [Nat.ceil_lt_add_one hya_pos.le]
  have h3 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 ⌈y ^ α_stab⌉₊) (h1.trans h2)
  rw [Real.log_pow, Real.log_mul (by norm_num) hya_pos.ne', Real.log_rpow hy_pos] at h3
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, show α_stab * (Real.log y / Real.log 2) + 1 =
      (α_stab * Real.log y + Real.log 2) / Real.log 2 by field_simp [hl2.ne'],
    le_div_iff₀ hl2]
  linarith

theorem small_uniform_linear_c {c : ℕ} (hc : c % 2 = 1) {C rate : ℝ} (hC : 0 < C) {L0 : ℕ}
    (hB : FixedBarrierLinearC c C rate L0) (N0 : ℕ) (hN0 : 1 ≤ N0) (hL : L0 ≤ Nat.log 2 N0)
    (v : ℝ) (Y : ℕ) (hY2 : 2 ≤ Y) (hY : (Y : ℝ) < (Real.exp v) ^ (α_stab ^ 2)) :
    oddSyracuseBadRatioC c N0 (Y : ℝ) ≤
      2 * C * (α_stab ^ 2 / Real.log 2 * v + 1) * Real.exp (-(rate * (Nat.log 2 N0 : ℝ))) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  set t := Nat.log 2 Y + 1
  have hYt : Y < 2 ^ t := Nat.lt_pow_succ_log_self (by norm_num) Y
  have htY : 2 ^ t ≤ 2 * Y := by
    rw [show t = Nat.log 2 Y + 1 from rfl, pow_succ]
    have := Nat.pow_log_le_self 2 (by omega : Y ≠ 0); omega
  have htv : (t : ℝ) ≤ α_stab ^ 2 / Real.log 2 * v + 1 := by
    have h1 : (2 : ℝ) ^ Nat.log 2 Y ≤ (Y : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : Y ≠ 0)
    have h2 : (Nat.log 2 Y : ℝ) * Real.log 2 ≤ Real.log (Y : ℝ) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
    have h3 : Real.log (Y : ℝ) < α_stab ^ 2 * v := by
      have := Real.log_lt_log hY0 hY
      rwa [Real.log_rpow (Real.exp_pos v), Real.log_exp] at this
    have h4 : (Nat.log 2 Y : ℝ) ≤ α_stab ^ 2 / Real.log 2 * v := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]; linarith
    have htcast : (t : ℝ) = (Nat.log 2 Y : ℝ) + 1 := by dsimp only [t]; push_cast; rfl
    linarith
  have he := e_fixed_linear_c hC hB N0 hN0 hL t
  unfold eC at he; rw [div_le_iff₀ (by positivity)] at he
  have hcount : (oddSyracuseBadCountC c N0 Y : ℝ) ≤ (EC c N0 (2 ^ t) : ℝ) := by
    exact_mod_cast (oddSyracuseBadCountC_le_EC hc).trans (EC_mono c N0 (by omega))
  have h2t : (2 : ℝ) ^ t ≤ 2 * (Y : ℝ) := by exact_mod_cast htY
  have hD : 0 ≤ C * Real.exp (-(rate * (Nat.log 2 N0 : ℝ))) := by positivity
  unfold oddSyracuseBadRatioC; rw [Nat.floor_natCast, div_le_iff₀ hY0]
  calc (oddSyracuseBadCountC c N0 Y : ℝ)
      ≤ (C * (t : ℝ) * Real.exp (-(rate * (Nat.log 2 N0 : ℝ)))) * (2 : ℝ) ^ t := hcount.trans he
    _ ≤ (C * (t : ℝ) * Real.exp (-(rate * (Nat.log 2 N0 : ℝ)))) * (2 * (Y : ℝ)) := by gcongr
    _ ≤ (C * (α_stab ^ 2 / Real.log 2 * v + 1) * Real.exp (-(rate * (Nat.log 2 N0 : ℝ)))) *
          (2 * (Y : ℝ)) := by gcongr
    _ = _ := by ring

private lemma large_uniform_linear_c {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {C rate : ℝ} (hC : 0 < C) {L0 : ℕ} (hB : FixedBarrierLinearC c C rate L0)
    {X_t C_t C_m : ℝ} (hTop : TopTransferBoundC c X_t C_t C_m)
    {Cs Xs : ℝ}
    (hIter : let K1 : ℝ := 2 * Cs / (1 - α_stab ^ (-(1 / 8 : ℝ)))
      ∀ (N0 : ℕ), 1 ≤ N0 → ∀ (v : ℝ), 0 < v → max Y_dom_stab Xs ≤ Real.exp v →
        (N0 : ℝ) ≤ Real.exp v → ∀ (y : ℝ), (Real.exp v) ^ α_stab ≤ y →
          ∃ x1 : ℝ, Real.exp v ≤ x1 ∧ x1 < (Real.exp v) ^ α_stab ∧
            pWinC c N0 y ≤ pWinC c N0 (x1 ^ α_stab) + K1 * (Real.log x1) ^ (-(1 / 8 : ℝ)) ∧
            pWinC c N0 y ≤ pWinC c N0 (x1 ^ α_stab) + K1 * v ^ (-(1 / 8 : ℝ)) ∧
            ∀ B : ℝ, (∀ ℓ ∈ Finset.Icc (Nat.log 2 ⌈x1 ^ α_stab⌉₊) (Nat.log 2 ⌈(x1 ^ α_stab) ^ α_stab⌉₊),
              eC c N0 (ℓ + 1) ≤ B) → pWinC c N0 y ≤ C_dom_stab * B + K1 * v ^ (-(1 / 8 : ℝ)))
    (N0 : ℕ) (hN0 : 1 ≤ N0) (hL : L0 ≤ Nat.log 2 N0)
    (v : ℝ) (hv1 : 1 ≤ v) (hmax : max Y_dom_stab Xs ≤ Real.exp v)
    (hXt : X_t ≤ Real.exp v) (hN0v : (N0 : ℝ) ≤ Real.exp v)
    (Y : ℕ) (hY : (Real.exp v) ^ (α_stab ^ 2) ≤ (Y : ℝ)) :
    let K1 : ℝ := 2 * Cs / (1 - α_stab ^ (-(1 / 8 : ℝ)))
    oddSyracuseBadRatioC c N0 (Y : ℝ) ≤
      (102 + C_t) * v ^ (-(1 / 8 : ℝ)) +
      C_m * (C_dom_stab * C * (α_stab ^ 3 / Real.log 2 * v + 2) *
        Real.exp (-(rate * (Nat.log 2 N0 : ℝ))) + K1 * v ^ (-(1 / 8 : ℝ))) := by
  have _ := hc; have _ := hc3
  intro K1
  have hv0 : 0 < v := by linarith
  have hev0 : 0 < Real.exp v := Real.exp_pos v
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hY_ge_ev : Real.exp v ≤ (Y : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp hv0.le)
      (by norm_num [α_stab] : (1 : ℝ) ≤ α_stab ^ 2)
    rw [Real.rpow_one] at h1; exact h1.trans hY
  have hY_top : (Real.exp v) ^ α_stab ≤ (Y : ℝ) ^ (1 / α_stab) := by
    have heq : (Real.exp v) ^ α_stab = ((Real.exp v) ^ (α_stab ^ 2)) ^ (1 / α_stab) := by
      rw [← Real.rpow_mul hev0.le]; congr 1; norm_num [α_stab]
    rw [heq]; exact Real.rpow_le_rpow (by positivity) hY (by norm_num [α_stab])
  have htop := hTop.2.2.2 N0 hN0 Y (hXt.trans hY_ge_ev)
  have h51 : (Y : ℝ) ^ (-(1 / 51 : ℝ)) ≤ 51 * v ^ (-(1 / 8 : ℝ)) := by
    have h1 : (Y : ℝ) ^ (-(1 / 51 : ℝ)) ≤ (Real.exp v) ^ (-(1 / 51 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hev0 hY_ge_ev (by norm_num)
    have h2 : (Real.exp v) ^ (-(1 / 51 : ℝ)) ≤ 51 * v⁻¹ := by
      rw [← Real.exp_mul, show v * -(1 / 51 : ℝ) = -(v / 51) by ring, Real.exp_neg]
      have h3 : v / 51 ≤ Real.exp (v / 51) := by linarith [Real.add_one_le_exp (v / 51)]
      exact (inv_anti₀ (by positivity) h3).trans_eq (by field_simp)
    have h4 : v⁻¹ ≤ v ^ (-(1 / 8 : ℝ)) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
    linarith
  have hlogY : (Real.log (Y : ℝ)) ^ (-(1 : ℝ)) ≤ v ^ (-(1 / 8 : ℝ)) := by
    have h1 : v ≤ Real.log (Y : ℝ) := by
      rw [← Real.log_exp v]; exact Real.log_le_log hev0 hY_ge_ev
    have h2 : (Real.log (Y : ℝ)) ^ (-(1 : ℝ)) ≤ v ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hv0 h1 (by norm_num)
    have h3 : v ^ (-(1 : ℝ)) ≤ v ^ (-(1 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
    exact h2.trans h3
  obtain ⟨x1, hx1lo, hx1hi, _, _, hwin_B⟩ := hIter N0 hN0 v hv0 hmax hN0v _ hY_top
  have hx1_gt1 : 1 < x1 := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr hv0) hx1lo
  have hx1_pos : 0 < x1 := by linarith
  have hy1_ge2 : 2 ≤ x1 ^ α_stab := by
    have hYdom : (2 : ℝ) ≤ Y_dom_stab := by
      unfold Y_dom_stab
      exact (by norm_num : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ)).trans_le
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
    have h1 : Y_dom_stab ≤ x1 := (le_max_left _ _).trans (hmax.trans hx1lo)
    have h2 : x1 ≤ x1 ^ α_stab := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx1_gt1.le (by norm_num [α_stab] : (1 : ℝ) ≤ α_stab)
    linarith
  set Bval : ℝ := C * (α_stab ^ 3 / Real.log 2 * v + 2) * Real.exp (-(rate * (Nat.log 2 N0 : ℝ)))
  have hpwin_bd : pWinC c N0 ((Y : ℝ) ^ (1 / α_stab)) ≤ C_dom_stab * Bval + K1 * v ^ (-(1 / 8 : ℝ)) := by
    refine hwin_B Bval fun ℓ hℓ => ?_
    have hℓ_hi := (Finset.mem_Icc.mp hℓ).2
    have hℓ_r : (ℓ : ℝ) ≤ α_stab * Real.logb 2 (x1 ^ α_stab) + 1 :=
      (by exact_mod_cast hℓ_hi : (ℓ : ℝ) ≤ _).trans (log_ceil_rpow_le hy1_ge2)
    have hlx1 : Real.log x1 < α_stab * v := by
      have := Real.log_lt_log hx1_pos hx1hi
      rwa [Real.log_rpow hev0, Real.log_exp] at this
    have hℓ1 : (ℓ : ℝ) + 1 ≤ α_stab ^ 3 / Real.log 2 * v + 2 := by
      rw [Real.logb, Real.log_rpow hx1_pos] at hℓ_r
      have hmul : α_stab * (α_stab * Real.log x1 / Real.log 2) ≤ α_stab ^ 3 / Real.log 2 * v := by
        rw [show α_stab * (α_stab * Real.log x1 / Real.log 2) =
              α_stab ^ 2 * Real.log x1 / Real.log 2 by ring,
          div_mul_eq_mul_div, div_le_div_iff_of_pos_right hl2]
        nlinarith [sq_nonneg α_stab, hlx1]
      linarith
    have hD : 0 ≤ C * Real.exp (-(rate * (Nat.log 2 N0 : ℝ))) := by positivity
    exact (e_fixed_linear_c hC hB N0 hN0 hL (ℓ + 1)).trans (by
      push_cast; dsimp only [Bval]; nlinarith)
  have hCt_pos : 0 < C_t := hTop.2.1
  have hCm_pos : 0 < C_m := hTop.2.2.1
  calc oddSyracuseBadRatioC c N0 (Y : ℝ)
      ≤ 2 * (Y : ℝ) ^ (-(1 / 51 : ℝ)) + C_t * (Real.log (Y : ℝ)) ^ (-(1 : ℝ)) +
          C_m * pWinC c N0 ((Y : ℝ) ^ (1 / α_stab)) := htop
    _ ≤ 2 * (51 * v ^ (-(1 / 8 : ℝ))) + C_t * v ^ (-(1 / 8 : ℝ)) +
          C_m * (C_dom_stab * Bval + K1 * v ^ (-(1 / 8 : ℝ))) :=
        add_le_add (add_le_add (by linarith) (mul_le_mul_of_nonneg_left hlogY hCt_pos.le))
          (mul_le_mul_of_nonneg_left hpwin_bd hCm_pos.le)
    _ = _ := by dsimp only [Bval]; ring

theorem even_to_odd_Icc_shortcut_bound {c : ℕ} (hc : c % 2 = 1) (N0 : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) (hO : ∀ Y : ℕ, (oddSyracuseBadCountC c N0 Y : ℝ) ≤ ε * (Y : ℝ)) :
    ∀ X : ℕ, (AC c N0 X : ℝ) ≤ 2 * ε * (X : ℝ) := fun X => by
  induction X using Nat.strong_induction_on with
  | _ X ih =>
    rcases Nat.eq_zero_or_pos X with rfl | hpos
    · simp [AC]
    · set S := (Finset.Icc 1 X).filter (ExcShortcutC c N0)
      have hsplit : S.card =
          (S.filter (fun n => n % 2 = 1)).card + (S.filter (fun n => ¬ n % 2 = 1)).card :=
        (Finset.card_filter_add_card_filter_not _).symm
      have hodd : (S.filter (fun n => n % 2 = 1)).card ≤ oddSyracuseBadCountC c N0 X :=
        Finset.card_le_card fun n hn => by
          simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
          exact ⟨hn.1.1, hn.1.1.1, hn.2, fun k => by
            obtain ⟨t, ht⟩ := syr_iterate_in_shortcut_orbit hc hn.2 hn.1.1.1 k
            rw [← ht]; exact hn.1.2 t⟩
      have heven : (S.filter (fun n => ¬ n % 2 = 1)).card ≤ AC c N0 (X / 2) :=
        Finset.card_le_card_of_injOn (fun n => n / 2)
          (fun n hn => by
            simp only [S, Finset.coe_filter, Finset.mem_filter, Finset.mem_Icc,
              Set.mem_ofPred_eq] at hn ⊢
            exact ⟨⟨by omega, Nat.div_le_div_right hn.1.1.2⟩, fun k => by
              have hk := hn.1.2 (k + 1)
              rwa [Function.iterate_succ_apply, collatzShortcutC_of_even (by omega)] at hk⟩)
          (fun a ha b hb hab => by
            simp only [S, Finset.coe_filter, Finset.mem_filter, Finset.mem_Icc,
              Set.mem_ofPred_eq] at ha hb
            dsimp only at hab; omega)
      have hrec : (AC c N0 X : ℝ) ≤ (oddSyracuseBadCountC c N0 X : ℝ) + (AC c N0 (X / 2) : ℝ) := by
        change (S.card : ℝ) ≤ _; exact_mod_cast (hsplit.symm ▸ Nat.add_le_add hodd heven)
      nlinarith [ih (X / 2) (Nat.div_lt_self hpos (by norm_num)),
        (Nat.cast_div_le : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) / 2), hO X]

/-! ## 3. Master Zero-`delta` Tier 1 Stitching Theorem (All Odd `c ≥ 1`, `3 ∤ c`) -/

/-- Zero-`delta` Tier 1 stitching engine: turns any `FixedBarrierLinearC c C rate L0` and
`TopTransferBoundC c X_t C_t C_m` into a uniform-in-`(N0, X)` power-saving bound on
`collatzShortcutC c` with exact exponent `(1 / 9) * (rate / Real.log 2)`. -/
theorem odd_c_shortcut_tier1_of_top_transfer {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {C rate : ℝ} (hC : 0 < C) (hrate : 0 < rate) {L0 : ℕ}
    (hB : FixedBarrierLinearC c C rate L0)
    {X_t C_t C_m : ℝ} (hTop : TopTransferBoundC c X_t C_t C_m) :
    let c' : ℝ := (1 / 9 : ℝ) * (rate / Real.log 2)
    ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter (ExcShortcutC c N0)).card : ℝ) ≤
        K * (N0 : ℝ) ^ (-c') * (X : ℝ) := by
  intro c'
  obtain ⟨Cs, Xs, _hCs, _, hK1_pos, hIter⟩ := odd_c_unconditional_iterated_window_bound hc hc3
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2_lt1 : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
  have hc'_pos : 0 < c' := mul_pos (by norm_num) (div_pos hrate hl2)
  set K1 : ℝ := 2 * Cs / (1 - α_stab ^ (-(1 / 8 : ℝ)))
  have hCt_pos : 0 < C_t := hTop.2.1
  have hCm_pos : 0 < C_m := hTop.2.2.1
  set Mth : ℝ := max (max Y_dom_stab Xs) (max X_t 1)
  set Lstar : ℕ := max L0 (max ⌈16 / rate ^ 2⌉₊ (logStartupGuard Mth ((16 / 9 : ℝ) * rate))) + 1
  set Ksmall_lin : ℝ := 2 * C * (α_stab ^ 2 / Real.log 2 + 1)
  set Klarge_lin : ℝ := (102 + C_t) + C_m * (C_dom_stab * C * (α_stab ^ 3 / Real.log 2 + 2) + K1)
  set Ks : ℝ := max (max Ksmall_lin Klarge_lin) (((2 : ℝ) ^ Lstar) ^ c') * Real.exp ((1 / 9 : ℝ) * rate)
  have hKs_pos : 0 < Ks := mul_pos
    (lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) c') (le_max_right _ _)) (Real.exp_pos _)
  refine ⟨2 * Ks, by linarith, fun N0 hN0 X hX => ?_⟩
  have hN0pos : (0 : ℝ) < (N0 : ℝ) := by exact_mod_cast (by omega : 0 < N0)
  have hO : ∀ Y : ℕ, (oddSyracuseBadCountC c N0 Y : ℝ) ≤ (Ks * (N0 : ℝ) ^ (-c')) * (Y : ℝ) := by
    intro Y
    rcases Nat.lt_or_ge Y 2 with hYlt | hY2
    · rw [oddSyracuseBadCountC_small c N0 Y hN0 (by omega)]; simp; positivity
    · have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
      rw [show (oddSyracuseBadCountC c N0 Y : ℝ) ≤ (Ks * (N0 : ℝ) ^ (-c')) * (Y : ℝ) ↔
        oddSyracuseBadRatioC c N0 (Y : ℝ) ≤ Ks * (N0 : ℝ) ^ (-c') by
          unfold oddSyracuseBadRatioC; rw [Nat.floor_natCast, div_le_iff₀ hYpos]]
      set L := Nat.log 2 N0
      by_cases hsmall : L < Lstar
      · have hN0le : (N0 : ℝ) ≤ (2 : ℝ) ^ Lstar := by
          exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) N0).le.trans
            (Nat.pow_le_pow_right (by norm_num) hsmall)
        have hpow := Real.rpow_le_rpow hN0pos.le hN0le hc'_pos.le
        have hcancel : (N0 : ℝ) ^ c' * (N0 : ℝ) ^ (-c') = 1 := by rw [← Real.rpow_add hN0pos]; simp
        have he1 : 1 ≤ Real.exp ((1 / 9 : ℝ) * rate) := Real.one_le_exp (by positivity)
        have hp := Real.rpow_pos_of_pos hN0pos (-c')
        calc oddSyracuseBadRatioC c N0 (Y : ℝ) ≤ 1 :=
              oddSyracuseBadRatioC_le_one c N0 (by exact_mod_cast (by omega : 1 ≤ Y))
          _ ≤ ((2 : ℝ) ^ Lstar) ^ c' * (N0 : ℝ) ^ (-c') := by nlinarith
          _ ≤ Ks * (N0 : ℝ) ^ (-c') := by
              refine mul_le_mul_of_nonneg_right ?_ hp.le
              dsimp only [Ks]
              nlinarith [le_max_right (max Ksmall_lin Klarge_lin) (((2 : ℝ) ^ Lstar) ^ c'),
                Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ Lstar) c']
      · push Not at hsmall
        have hL0 : L0 ≤ L := le_trans (le_trans (le_max_left _ _) (Nat.le_succ _)) hsmall
        have hL1N : 1 ≤ L := (Nat.succ_pos _).trans_le hsmall
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1N
        have hLc : 16 / rate ^ 2 ≤ (L : ℝ) := (Nat.le_ceil _).trans (by
          exact_mod_cast (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
            (Nat.le_succ _)).trans hsmall)
        have hLlog : logStartupGuard Mth ((16 / 9 : ℝ) * rate) ≤ L :=
          (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_succ _)).trans hsmall
        set v : ℝ := Real.exp ((8 / 9 : ℝ) * rate * (L : ℝ))
        have hv1 : 1 ≤ v := Real.one_le_exp (by positivity)
        have hevM : Mth ≤ Real.exp v :=
          (show Mth ≤ v by
            simpa [v, show (16 / 9 : ℝ) * rate * (L : ℝ) / 2 = (8 / 9 : ℝ) * rate * (L : ℝ) by ring]
              using exp_half_rate_ge_of_logStartupGuard (by positivity : 0 < (16 / 9 : ℝ) * rate) hLlog).trans
            (by linarith [Real.add_one_le_exp v])
        have hN0v : (N0 : ℝ) ≤ Real.exp v := by
          have hN0lt : (N0 : ℝ) < (2 : ℝ) ^ (L + 1) := by
            exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N0
          have hq : ((8 / 9 : ℝ) * rate * (L : ℝ)) ^ 2 / 2 ≤ v := by
            simpa [v] using Real.pow_div_factorial_le_exp (x := (8 / 9 : ℝ) * rate * (L : ℝ)) (by positivity) 2
          have h1 : 16 ≤ rate ^ 2 * (L : ℝ) := by rw [div_le_iff₀ (by positivity)] at hLc; linarith
          rw [show (2 : ℝ) ^ (L + 1) = Real.exp (((L : ℝ) + 1) * Real.log 2) by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; push_cast; ring_nf] at hN0lt
          exact hN0lt.le.trans (Real.exp_le_exp.mpr
            ((by nlinarith : ((L : ℝ) + 1) * Real.log 2 ≤ ((8 / 9 : ℝ) * rate * (L : ℝ)) ^ 2 / 2).trans hq))
        have hbal1 : v * Real.exp (-(rate * (L : ℝ))) = Real.exp (-((1 / 9 : ℝ) * rate * (L : ℝ))) := by
          dsimp only [v]; rw [← Real.exp_add]; congr 1; ring
        have hbal2 : Real.exp (-(rate * (L : ℝ))) ≤ Real.exp (-((1 / 9 : ℝ) * rate * (L : ℝ))) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hbal3 : v ^ (-(1 / 8 : ℝ)) = Real.exp (-((1 / 9 : ℝ) * rate * (L : ℝ))) := by
          rw [Real.rpow_def_of_pos (by linarith : 0 < v), Real.log_exp]; congr 1; ring
        set E1 : ℝ := Real.exp (-((1 / 9 : ℝ) * rate * (L : ℝ)))
        have hE1_pos : 0 < E1 := Real.exp_pos _
        have hE1_to_N0 : E1 ≤ Real.exp ((1 / 9 : ℝ) * rate) * (N0 : ℝ) ^ (-c') := by
          have hlogN0 : Real.log (N0 : ℝ) < ((L : ℝ) + 1) * Real.log 2 := by
            have hlt := Real.log_lt_log hN0pos
              (by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N0 : (N0 : ℝ) < 2 ^ (L + 1))
            rw [Real.log_pow] at hlt; push_cast at hlt; linarith
          rw [Real.rpow_def_of_pos hN0pos, ← Real.exp_add]; apply Real.exp_le_exp.mpr
          have hm := mul_le_mul_of_nonneg_right hlogN0.le hc'_pos.le
          have heq : ((L : ℝ) + 1) * Real.log 2 * c' = (1 / 9 : ℝ) * rate * ((L : ℝ) + 1) := by
            dsimp only [c']; field_simp [hl2.ne']
          linarith
        have hratio_E1 : oddSyracuseBadRatioC c N0 (Y : ℝ) ≤ max Ksmall_lin Klarge_lin * E1 := by
          by_cases hYlt' : (Y : ℝ) < (Real.exp v) ^ (α_stab ^ 2)
          · have hs := small_uniform_linear_c hc hC hB N0 hN0 hL0 v Y hY2 hYlt'
            have h1 : (α_stab ^ 2 / Real.log 2 * v + 1) * Real.exp (-(rate * (L : ℝ))) ≤
                (α_stab ^ 2 / Real.log 2 + 1) * E1 := by
              rw [add_mul, mul_assoc, hbal1, one_mul]; nlinarith [hbal2]
            have h2 : oddSyracuseBadRatioC c N0 (Y : ℝ) ≤ Ksmall_lin * E1 := by
              dsimp only [Ksmall_lin]; nlinarith [hC, h1, hs]
            exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hE1_pos.le)
          · push Not at hYlt'
            have hl := large_uniform_linear_c hc hc3 hC hB hTop hIter N0 hN0 hL0 v hv1
              ((le_max_left _ _).trans hevM)
              ((le_trans (le_max_left _ _) (le_max_right _ _)).trans hevM) hN0v Y hYlt'
            have h1 : (α_stab ^ 3 / Real.log 2 * v + 2) * Real.exp (-(rate * (L : ℝ))) ≤
                (α_stab ^ 3 / Real.log 2 + 2) * E1 := by
              rw [add_mul, mul_assoc, hbal1]; nlinarith [hbal2]
            have h2 : oddSyracuseBadRatioC c N0 (Y : ℝ) ≤ Klarge_lin * E1 := by
              rw [hbal3] at hl
              have hl' : oddSyracuseBadRatioC c N0 (Y : ℝ) ≤
                  (102 + C_t) * E1 + C_m * (C_dom_stab * C * ((α_stab ^ 3 / Real.log 2 * v + 2) *
                    Real.exp (-(rate * (L : ℝ)))) + K1 * E1) := by
                simpa only [mul_assoc] using hl
              have hstep : C_dom_stab * C * ((α_stab ^ 3 / Real.log 2 * v + 2) *
                    Real.exp (-(rate * (L : ℝ)))) ≤
                  C_dom_stab * C * ((α_stab ^ 3 / Real.log 2 + 2) * E1) :=
                mul_le_mul_of_nonneg_left h1 (mul_nonneg C_dom_stab_pos.le hC.le)
              have hstep2 : C_m * (C_dom_stab * C * ((α_stab ^ 3 / Real.log 2 * v + 2) *
                    Real.exp (-(rate * (L : ℝ)))) + K1 * E1) ≤
                  C_m * (C_dom_stab * C * ((α_stab ^ 3 / Real.log 2 + 2) * E1) + K1 * E1) :=
                mul_le_mul_of_nonneg_left (add_le_add hstep le_rfl) hCm_pos.le
              have heq : (102 + C_t) * E1 + C_m * (C_dom_stab * C * ((α_stab ^ 3 / Real.log 2 + 2) * E1) + K1 * E1) =
                  Klarge_lin * E1 := by dsimp only [Klarge_lin]; ring
              linarith [hl', hstep2, heq]
            exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hE1_pos.le)
        calc oddSyracuseBadRatioC c N0 (Y : ℝ)
            ≤ max Ksmall_lin Klarge_lin * E1 := hratio_E1
          _ ≤ max Ksmall_lin Klarge_lin * (Real.exp ((1 / 9 : ℝ) * rate) * (N0 : ℝ) ^ (-c')) :=
              mul_le_mul_of_nonneg_left hE1_to_N0 (le_trans (by positivity) (le_max_left _ _))
          _ = (max Ksmall_lin Klarge_lin * Real.exp ((1 / 9 : ℝ) * rate)) * (N0 : ℝ) ^ (-c') := by ring
          _ ≤ Ks * (N0 : ℝ) ^ (-c') :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
                (Real.rpow_nonneg hN0pos.le _)
  have hAC := even_to_odd_Icc_shortcut_bound hc N0 (by positivity) hO X
  change (AC c N0 X : ℝ) ≤ 2 * Ks * (N0 : ℝ) ^ (-c') * (X : ℝ)
  linarith

/-- Literal standard `collatzStep` Tier 1 bound from any `TopTransferBoundC 1`. -/
theorem collatzStep_tier1_of_top_transfer {C rate : ℝ} (hC : 0 < C) (hrate : 0 < rate) {L0 : ℕ}
    (hB : FixedBarrierLinearC 1 C rate L0)
    {X_t C_t C_m : ℝ} (hTop : TopTransferBoundC 1 X_t C_t C_m) :
    let c' : ℝ := (1 / 9 : ℝ) * (rate / Real.log 2)
    ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter
          (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤
        K * (N0 : ℝ) ^ (-c') * (X : ℝ) := by
  intro c'
  obtain ⟨K, hK, hbd⟩ := odd_c_shortcut_tier1_of_top_transfer (by decide) (by decide) hC hrate hB hTop
  refine ⟨K, hK, fun N0 hN0 X hX => ?_⟩
  have hsub : (Finset.Icc 1 X).filter
      (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N) ⊆
      (Finset.Icc 1 X).filter (ExcShortcutC 1 N0) := fun N hN => by
    rw [Finset.mem_filter] at hN ⊢
    refine ⟨hN.1, fun k => ?_⟩
    obtain ⟨m, hm⟩ := col_orbit_subset_shortcut N k
    rw [← hm]; exact hN.2 m
  exact (by exact_mod_cast Finset.card_le_card hsub : _ ≤ _).trans (hbd N0 hN0 X hX)

/-- Concrete `cPrimeTier1Concrete`, rational `1 / 200`, and asymptotic `cramerPowerSavingCeiling / 9 - eps`
corollaries from `TopTransferBoundC`. -/
theorem odd_c_tier1_headline_bundle_of_top_transfer
    (hTopAll : ∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      ∃ X_t C_t C_m : ℝ, TopTransferBoundC c X_t C_t C_m) :
    (∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter
          (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤
        K * (N0 : ℝ) ^ (-cPrimeTier1Concrete) * (X : ℝ)) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter
          (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤
        K * (N0 : ℝ) ^ (-cPrimeTier1Rational) * (X : ℝ)) ∧
    (∀ eps : ℝ, 0 < eps →
      ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
        (((Finset.Icc 1 X).filter
            (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤
          K * (N0 : ℝ) ^ (-(cPrimeTier1Limit - eps)) * (X : ℝ)) ∧
    (∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
        (((Finset.Icc 1 X).filter (ExcShortcutC c N0)).card : ℝ) ≤
          K * (N0 : ℝ) ^ (-cPrimeTier1Concrete) * (X : ℝ)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨X1, Ct1, Cm1, hTop1⟩ := hTopAll 1 (by decide) (by decide)
  obtain ⟨C1, hC1, L1, hB1⟩ :=
    fixedBarrier_failure_count_sharp_concrete_odd_c (c := 1) (by decide) (by decide)
  have hconc := collatzStep_tier1_of_top_transfer hC1 cBSharpConcrete_pos hB1 hTop1
  have hrat : ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter
          (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤
        K * (N0 : ℝ) ^ (-cPrimeTier1Rational) * (X : ℝ) := by
    obtain ⟨K, hK, hbd⟩ := hconc
    refine ⟨K, hK, fun N0 hN0 X hX => (hbd N0 hN0 X hX).trans ?_⟩
    have hpow : (N0 : ℝ) ^ (-cPrimeTier1Concrete) ≤ (N0 : ℝ) ^ (-cPrimeTier1Rational) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN0)
        (by linarith [nashida_tier1_exponent_comparisons.2.1])
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hK.le) (Nat.cast_nonneg X)
  have hlim : ∀ eps : ℝ, 0 < eps →
      ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
        (((Finset.Icc 1 X).filter
            (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤
          K * (N0 : ℝ) ^ (-(cPrimeTier1Limit - eps)) * (X : ℝ) := fun eps heps => by
    by_cases hbig : cPrimeTier1Limit ≤ eps
    · refine ⟨1, one_pos, fun N0 hN0 X _ => ?_⟩
      have hcard : (((Finset.Icc 1 X).filter
          (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤
          (X : ℝ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp : (Finset.Icc 1 X).card ≤ X)
      have hpow : (1 : ℝ) ≤ (N0 : ℝ) ^ (-(cPrimeTier1Limit - eps)) :=
        Real.one_le_rpow (by exact_mod_cast hN0) (by linarith)
      nlinarith [Nat.cast_nonneg (α := ℝ) X]
    · push Not at hbig
      set epsB : ℝ := 9 * Real.log 2 * eps
      have hepsB_pos : 0 < epsB := by positivity
      have hepsB_lt : epsB < cramerFixedBarrierCeiling := by
        have heq : cramerFixedBarrierCeiling = 9 * Real.log 2 * cPrimeTier1Limit := by
          unfold cPrimeTier1Limit cramerPowerSavingCeiling; field_simp [hl2.ne']
        rw [heq]; exact mul_lt_mul_of_pos_left hbig (by positivity)
      obtain ⟨Ce, hCe, Le, hBe⟩ :=
        fixedBarrier_failure_count_cramer_eps_odd_c (c := 1) (by decide) (by decide) hepsB_pos hepsB_lt
      have heq_exp : (1 / 9 : ℝ) * ((cramerFixedBarrierCeiling - epsB) / Real.log 2) =
          cPrimeTier1Limit - eps := by
        unfold cPrimeTier1Limit cramerPowerSavingCeiling; dsimp only [epsB]; field_simp [hl2.ne']
      simpa only [heq_exp] using
        collatzStep_tier1_of_top_transfer hCe (sub_pos.mpr hepsB_lt) hBe hTop1
  have hodd_c : ∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
        (((Finset.Icc 1 X).filter (ExcShortcutC c N0)).card : ℝ) ≤
          K * (N0 : ℝ) ^ (-cPrimeTier1Concrete) * (X : ℝ) := fun c hc hc3 => by
    obtain ⟨Xc, Ctc, Cmc, hTopc⟩ := hTopAll c hc hc3
    obtain ⟨Cc, hCc, Lc, hBc⟩ := fixedBarrier_failure_count_sharp_concrete_odd_c hc hc3
    exact odd_c_shortcut_tier1_of_top_transfer hc hc3 hCc cBSharpConcrete_pos hBc hTopc
  exact ⟨hconc, hrat, hlim, hodd_c⟩

/-- Unconditional discharge of `TopTransferBoundC` for all odd `c ≥ 1` (`3 ∤ c`) from `PT #330`. -/
theorem topTransferBoundC_uncond {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    ∃ X_t C_t C_m : ℝ, TopTransferBoundC c X_t C_t C_m := by
  simpa only [TopTransferBoundC, Nat.cast_one] using
    oddSyracuseBadRatioC_top_transfer_uncond hc hc3 1 le_rfl

/-- Unconditional concrete Tier 1 bound on literal `collatzStep` (`c' ≈ 0.00528988`, `> 1,508x` Nashida). -/
theorem collatzStep_tier1_unconditional_concrete :
    ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter
          (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤
        K * (N0 : ℝ) ^ (-cPrimeTier1Concrete) * (X : ℝ) :=
  (odd_c_tier1_headline_bundle_of_top_transfer (fun _ hc hc3 => topTransferBoundC_uncond hc hc3)).1

/-- Unconditional rational Tier 1 bound on literal `collatzStep` (`c' = 1 / 200 = 0.005`). -/
theorem collatzStep_tier1_unconditional_rational :
    ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter
          (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤
        K * (N0 : ℝ) ^ (-cPrimeTier1Rational) * (X : ℝ) :=
  (odd_c_tier1_headline_bundle_of_top_transfer (fun _ hc hc3 => topTransferBoundC_uncond hc hc3)).2.1

/-- Unconditional limit Tier 1 bound on literal `collatzStep` (`c' = cPrimeTier1Limit - ε`). -/
theorem collatzStep_tier1_unconditional_limit :
    ∀ eps : ℝ, 0 < eps →
      ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
        (((Finset.Icc 1 X).filter
            (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤
          K * (N0 : ℝ) ^ (-(cPrimeTier1Limit - eps)) * (X : ℝ) :=
  (odd_c_tier1_headline_bundle_of_top_transfer (fun _ hc hc3 => topTransferBoundC_uncond hc hc3)).2.2.1

/-- Unconditional concrete Tier 1 bound on `collatzShortcutC c` for all odd `c ≥ 1`, `3 ∤ c`. -/
theorem odd_c_shortcut_tier1_unconditional_concrete {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter (ExcShortcutC c N0)).card : ℝ) ≤
        K * (N0 : ℝ) ^ (-cPrimeTier1Concrete) * (X : ℝ) :=
  (odd_c_tier1_headline_bundle_of_top_transfer (fun _ h1 h2 => topTransferBoundC_uncond h1 h2)).2.2.2 c hc hc3

/-! ## 4. Non-Vacuity, Foil Witnesses, & Principal Declaration (`PT #331`) -/

/-- Literal `collatzStep` definition check and multi-foil separation witnesses (`c = 1`, `3x + 5`,
`c = 3` degeneracy, `3x - 1`, `5x + 1`). -/
theorem pt331_nonvacuity_and_foil_witnesses :
    (∀ n : ℕ, PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep n =
      if n % 2 = 0 then n / 2 else 3 * n + 1) ∧
    (1400 * cPrimeNashida < cPrimeTier1Rational ∧
      cPrimeTier1Rational < cPrimeTier1Concrete ∧
      1500 * cPrimeNashida < cPrimeTier1Concrete ∧
      cPrimeTier1Concrete < cPrimeTier1Limit ∧
      cPrimeTier1Limit < 1) ∧
    (PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep 1 = 4 ∧
      PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep 4 = 2 ∧
      PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep 2 = 1 ∧
      (collatzShortcutC 5)^[5] 19 = 19 ∧
      (collatzShortcutC 5)^[5] 23 = 23 ∧
      (∀ n : ℕ, collatzShortcutC 3 (3 * n) = 3 * collatzShortcutC 1 n) ∧
      ((fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n - 1) / 2)^[3] 5 = 5) ∧
      ((fun n : ℕ => if n % 2 = 0 then n / 2 else (5 * n + 1) / 2)^[7] 13 = 13)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  have hcmp := nashida_tier1_exponent_comparisons
  have hw := three_x_plus_5_cramer_nonvacuity_witness
  exact ⟨fun _ => rfl,
    ⟨hcmp.1, hcmp.2.1, hcmp.2.2, cPrimeTier1Concrete_lt_limit, cPrimeTier1Limit_lt_one⟩,
    ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
      hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨false, rfl⟩⟩

/-- **Principal Declaration (`PT #331`, Unconditional Tier 1 Headline Record):**
bundles all unconditional `0`-axiom Tier 1 bounds on literal `collatzStep` and odd `c ≥ 1` (`3 ∤ c`),
Nashida `r8` comparisons, multi-foil witnesses, and `collatz_conjecture_closed = false`. -/
theorem odd_c_tier1_fixed_barrier_headline_core :
    (∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X → (((Finset.Icc 1 X).filter (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤ K * (N0 : ℝ) ^ (-cPrimeTier1Concrete) * (X : ℝ)) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X → (((Finset.Icc 1 X).filter (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤ K * (N0 : ℝ) ^ (-cPrimeTier1Rational) * (X : ℝ)) ∧
    (∀ eps : ℝ, 0 < eps → ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X → (((Finset.Icc 1 X).filter (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤ K * (N0 : ℝ) ^ (-(cPrimeTier1Limit - eps)) * (X : ℝ)) ∧
    (∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 → ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X → (((Finset.Icc 1 X).filter (ExcShortcutC c N0)).card : ℝ) ≤ K * (N0 : ℝ) ^ (-cPrimeTier1Concrete) * (X : ℝ)) ∧
    ((∀ n : ℕ, PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep n = if n % 2 = 0 then n / 2 else 3 * n + 1) ∧
      (1400 * cPrimeNashida < cPrimeTier1Rational ∧ cPrimeTier1Rational < cPrimeTier1Concrete ∧ 1500 * cPrimeNashida < cPrimeTier1Concrete ∧ cPrimeTier1Concrete < cPrimeTier1Limit ∧ cPrimeTier1Limit < 1) ∧
      (PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep 1 = 4 ∧ PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep 4 = 2 ∧ PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep 2 = 1 ∧ (collatzShortcutC 5)^[5] 19 = 19 ∧ (collatzShortcutC 5)^[5] 23 = 23 ∧ (∀ n : ℕ, collatzShortcutC 3 (3 * n) = 3 * collatzShortcutC 1 n) ∧ ((fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n - 1) / 2)^[3] 5 = 5) ∧ ((fun n : ℕ => if n % 2 = 0 then n / 2 else (5 * n + 1) / 2)^[7] 13 = 13)) ∧
      (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false)) :=
  ⟨collatzStep_tier1_unconditional_concrete, collatzStep_tier1_unconditional_rational, collatzStep_tier1_unconditional_limit, fun _ hc hc3 => odd_c_shortcut_tier1_unconditional_concrete hc hc3, pt331_nonvacuity_and_foil_witnesses⟩

end

end PostTaoBridge.OddCTier1FixedBarrierHeadlineCore

/- APAF Bioinformatics | OddCTier1FixedBarrierHeadlineCore.lean | Approved | 2026-12-30 -/
