/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import PostTaoBridge.OddCWidenedTopTransferBase

/-!
# Odd-`c` Widened Top-Transfer Theorem (`PT #335`, Wave 105)

Iterates `oddSyracuseBadCountC_annular_step_uncond` (`OddCWidenedTopTransferBase`) 6 times along
`ySeq X 0 = X`, `ySeq X (j + 1) = ⌈(ySeq X j)^(1/α_stab)⌉₊ - 1` (`α_stab = 51/50`). Because
`(50 / 51)^6 = 15625000000 / 17596287801 < 9 / 10`, the trivial low-`n` tail drops unconditionally
from `2 * X^(-1/51)` (`PT #330`) to `<= 2 * X^(-1/10)` with `ys.card <= 6` and every window
endpoint satisfying `X^(4/5) <= y <= X`.

Zero custom axioms, zero Rhin, zero Mazur, zero `MeasureTheory`, zero `sorryAx`,
zero `native_decide`, zero `maxHeartbeats`.

Attribution: Hiroyuki Nashida (`doi:10.5281/zenodo.22986670`, `22986677`, tag `r8`),
Idris Ali Shaik (`SSRN 7290240`, `aiXiv:2610.02411`, `FirstPassageLinearTransport`),
Lech Mazur (`aiXiv:2609.01706`), Jaan Allikvere (`doi:10.5281/zenodo.21499244`),
Naoufal El Jaouhari (`doi:10.5281/zenodo.23377671`, `24143728`), Terence Tao (`arXiv:1909.03562`).
Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
-/

namespace PostTaoBridge.OddCWidenedTopTransferCore

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.OddCFirstPassageChernoffAndParamsBase
open PostTaoBridge.OddCFirstPassageStabilizationMainCore
open PostTaoBridge.OddCShaikEnvelopeBase
open PostTaoBridge.OddCShaikMazurTwoPieceStitchCore
open PostTaoBridge.OddCUnconditionalOneStepRecursionCore
open PostTaoBridge.OddCWidenedTopTransferBase

noncomputable section

/-- The 6-step annular threshold sequence `ySeq X 0 = X`,
`ySeq X (j + 1) = ⌈(ySeq X j)^(1/α_stab)⌉₊ - 1` (`α_stab = 51/50`). -/
noncomputable def ySeq (X : ℕ) : ℕ → ℕ
  | 0 => X
  | j + 1 => ⌈((ySeq X j : ℕ) : ℝ) ^ (1 / α_stab)⌉₊ - 1

/-- Exact integer certificate: `(50 / 51)^6 < 9 / 10`. -/
lemma fifty_fiftyone_pow6_lt_nine_tenths_nat : (50 : ℕ) ^ 6 * 10 < 51 ^ 6 * 9 := by norm_num

/-- Exact integer certificate: `22 / 25 < (50 / 51)^6`. -/
lemma twentytwo_twentyfifths_lt_fifty_fiftyone_pow6_nat : (51 : ℕ) ^ 6 * 22 < 50 ^ 6 * 25 := by
  norm_num

lemma fifty_fiftyone_pow6_lt_nine_tenths : ((50 : ℝ) / 51) ^ 6 < 9 / 10 := by norm_num

lemma twentytwo_twentyfifths_lt_fifty_fiftyone_pow6 : (22 : ℝ) / 25 < ((50 : ℝ) / 51) ^ 6 := by
  norm_num

lemma one_div_alpha_stab_eq : 1 / α_stab = (50 : ℝ) / 51 := by norm_num [α_stab]

/-- For every `y : ℕ`, `((⌈(y : ℝ)^(1/α_stab)⌉₊ - 1 : ℕ) : ℝ) ≤ (y : ℝ)^(1/α_stab)`. -/
lemma nat_ceil_rpow_pred_le (y : ℕ) :
    ((⌈(y : ℝ) ^ (1 / α_stab)⌉₊ - 1 : ℕ) : ℝ) ≤ (y : ℝ) ^ (1 / α_stab) := by
  by_cases hy : y = 0
  · subst hy; simp [α_stab]
  · have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hy
    have hp1 : (1 : ℝ) ≤ (y : ℝ) ^ (1 / α_stab) :=
      Real.one_le_rpow hy1 (by rw [one_div_alpha_stab_eq]; norm_num)
    have hceil1 : 1 ≤ ⌈(y : ℝ) ^ (1 / α_stab)⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
    rw [Nat.cast_sub hceil1, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ (y : ℝ) ^ (1 / α_stab))]

/-- For every `y : ℕ` with `4 ≤ (y : ℝ)`, `(1 / 2) * (y : ℝ)^(1/α_stab) ≤ ⌈y^(1/α_stab)⌉₊ - 1`. -/
lemma half_rpow_le_nat_ceil_rpow_pred {y : ℕ} (hy : (4 : ℝ) ≤ (y : ℝ)) :
    (1 / 2 : ℝ) * (y : ℝ) ^ (1 / α_stab) ≤ ((⌈(y : ℝ) ^ (1 / α_stab)⌉₊ - 1 : ℕ) : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (y : ℝ) ^ (1 / α_stab) := calc
    (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
    _ ≤ (2 : ℝ) ^ (2 * (1 / α_stab)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [one_div_alpha_stab_eq]; norm_num)
    _ = ((2 : ℝ) ^ (2 : ℝ)) ^ (1 / α_stab) := by rw [Real.rpow_mul (by norm_num)]
    _ = (4 : ℝ) ^ (1 / α_stab) := by norm_num
    _ ≤ (y : ℝ) ^ (1 / α_stab) :=
        Real.rpow_le_rpow (by norm_num) hy (by rw [one_div_alpha_stab_eq]; norm_num)
  have hceil1 : 1 ≤ ⌈(y : ℝ) ^ (1 / α_stab)⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
  rw [Nat.cast_sub hceil1, Nat.cast_one]
  linarith [Nat.le_ceil ((y : ℝ) ^ (1 / α_stab))]

lemma ySeq_le_rpow (X j : ℕ) :
    (ySeq X j : ℝ) ≤ (X : ℝ) ^ ((1 / α_stab) ^ j) := by
  induction j with
  | zero => simp [ySeq]
  | succ j ih =>
    have hq_nn : 0 ≤ (1 / α_stab) := by rw [one_div_alpha_stab_eq]; norm_num
    calc (ySeq X (j + 1) : ℝ)
        ≤ (ySeq X j : ℝ) ^ (1 / α_stab) := nat_ceil_rpow_pred_le (ySeq X j)
      _ ≤ ((X : ℝ) ^ ((1 / α_stab) ^ j)) ^ (1 / α_stab) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) ih hq_nn
      _ = (X : ℝ) ^ ((1 / α_stab) ^ j * (1 / α_stab)) :=
          (Real.rpow_mul (Nat.cast_nonneg X) _ _).symm
      _ = (X : ℝ) ^ ((1 / α_stab) ^ (j + 1)) := by rw [pow_succ]

lemma ySeq_le_self {X : ℕ} (hX : (1 : ℝ) ≤ (X : ℝ)) (j : ℕ) : (ySeq X j : ℝ) ≤ (X : ℝ) := by
  have hq_le : (1 / α_stab) ^ j ≤ 1 :=
    pow_le_one₀ (by rw [one_div_alpha_stab_eq]; norm_num)
      (by rw [one_div_alpha_stab_eq]; norm_num)
  exact (ySeq_le_rpow X j).trans
    ((Real.rpow_le_rpow_of_exponent_le hX hq_le).trans_eq (Real.rpow_one _))

lemma ySeq_pow6_le_nine_tenths {X : ℕ} (hX : (1 : ℝ) ≤ (X : ℝ)) :
    (ySeq X 6 : ℝ) ≤ (X : ℝ) ^ (9 / 10 : ℝ) := by
  refine (ySeq_le_rpow X 6).trans ?_
  rw [one_div_alpha_stab_eq]
  exact Real.rpow_le_rpow_of_exponent_le hX fifty_fiftyone_pow6_lt_nine_tenths.le

lemma ySeq_ge_rpow_17_20 {X : ℕ} (hX200 : (2 : ℝ) ^ 200 ≤ (X : ℝ)) :
    ∀ j : ℕ, j ≤ 6 →
      (1 / 2 : ℝ) ^ j * (X : ℝ) ^ ((1 / α_stab) ^ j) ≤ (ySeq X j : ℝ) ∧
        (X : ℝ) ^ (17 / 20 : ℝ) ≤ (ySeq X j : ℝ) := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) :=
    (by norm_num : (1 : ℝ) ≤ (2 : ℝ) ^ 200).trans hX200
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hgap : ∀ j : ℕ, j ≤ 6 →
      (X : ℝ) ^ (17 / 20 : ℝ) ≤ (1 / 2 : ℝ) ^ j * (X : ℝ) ^ ((1 / α_stab) ^ j) := fun j hj => by
    have hq_ge : (22 : ℝ) / 25 ≤ (1 / α_stab) ^ j := by
      rw [one_div_alpha_stab_eq]
      exact twentytwo_twentyfifths_lt_fifty_fiftyone_pow6.le.trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj)
    have h26 : (2 : ℝ) ^ 6 ≤ (X : ℝ) ^ (3 / 100 : ℝ) := calc
      (2 : ℝ) ^ 6 = ((2 : ℝ) ^ (200 : ℝ)) ^ (3 / 100 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (X : ℝ) ^ (3 / 100 : ℝ) :=
          Real.rpow_le_rpow (by positivity)
            (by simpa [Real.rpow_natCast] using hX200) (by norm_num)
    have hhalf_ge : (1 / 2 : ℝ) ^ 6 ≤ (1 / 2 : ℝ) ^ j :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    have hpow_ge : (X : ℝ) ^ (17 / 20 : ℝ) * (X : ℝ) ^ (3 / 100 : ℝ) ≤
        (X : ℝ) ^ ((1 / α_stab) ^ j) := by
      rw [← Real.rpow_add hX_pos]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    calc (X : ℝ) ^ (17 / 20 : ℝ)
        = (1 / 2 : ℝ) ^ 6 * ((X : ℝ) ^ (17 / 20 : ℝ) * (2 : ℝ) ^ 6) := by ring
      _ ≤ (1 / 2 : ℝ) ^ j * ((X : ℝ) ^ (17 / 20 : ℝ) * (X : ℝ) ^ (3 / 100 : ℝ)) :=
          mul_le_mul hhalf_ge
            (mul_le_mul_of_nonneg_left h26 (by positivity))
            (by positivity) (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ j * (X : ℝ) ^ ((1 / α_stab) ^ j) :=
          mul_le_mul_of_nonneg_left hpow_ge (by positivity)
  have h4_le_17_20 : (4 : ℝ) ≤ (X : ℝ) ^ (17 / 20 : ℝ) := calc
    (4 : ℝ) ≤ (2 : ℝ) ^ (170 : ℝ) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = ((2 : ℝ) ^ (200 : ℝ)) ^ (17 / 20 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]; norm_num
    _ ≤ (X : ℝ) ^ (17 / 20 : ℝ) :=
        Real.rpow_le_rpow (by positivity)
          (by simpa [Real.rpow_natCast] using hX200) (by norm_num)
  intro j
  induction j with
  | zero =>
    intro _; refine ⟨by simp [ySeq], ?_⟩
    simpa [ySeq] using hgap 0 (Nat.zero_le 6)
  | succ j ih =>
    intro hj
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hq_nn : 0 ≤ (1 / α_stab) := by rw [one_div_alpha_stab_eq]; norm_num
    have hq_le1 : (1 / α_stab) ≤ 1 := by rw [one_div_alpha_stab_eq]; norm_num
    have h1 : (1 / 2 : ℝ) ^ (j + 1) * (X : ℝ) ^ ((1 / α_stab) ^ (j + 1)) ≤
        (ySeq X (j + 1) : ℝ) := calc
      (1 / 2 : ℝ) ^ (j + 1) * (X : ℝ) ^ ((1 / α_stab) ^ (j + 1))
          = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * (X : ℝ) ^ ((1 / α_stab) ^ (j + 1))) := by
              rw [pow_succ']; ring
      _ ≤ (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ j) ^ (1 / α_stab) *
              ((X : ℝ) ^ ((1 / α_stab) ^ j)) ^ (1 / α_stab)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) (by positivity))
              (by norm_num)
            · have hj_le1 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
              have hj_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
              simpa using Real.rpow_le_rpow_of_exponent_ge hj_pos hj_le1 hq_le1
            · rw [← Real.rpow_mul hX_pos.le, ← pow_succ]
      _ = (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ j * (X : ℝ) ^ ((1 / α_stab) ^ j)) ^ (1 / α_stab)) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ (1 / 2 : ℝ) * (ySeq X j : ℝ) ^ (1 / α_stab) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ih1 hq_nn) (by norm_num)
      _ ≤ (ySeq X (j + 1) : ℝ) := half_rpow_le_nat_ceil_rpow_pred (h4_le_17_20.trans ih2)
    exact ⟨h1, (hgap (j + 1) hj).trans h1⟩

lemma ySeq_step_lt {y : ℕ} (hy : (2 : ℝ) ≤ (y : ℝ)) :
    ((⌈(y : ℝ) ^ (1 / α_stab)⌉₊ - 1 : ℕ) : ℝ) < (y : ℝ) := by
  refine (nat_ceil_rpow_pred_le y).trans_lt ?_
  calc (y : ℝ) ^ (1 / α_stab)
      < (y : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by rw [one_div_alpha_stab_eq]; norm_num)
    _ = (y : ℝ) := Real.rpow_one _

lemma oddSyracuseBadCountC_le_self (c N0 M : ℕ) : oddSyracuseBadCountC c N0 M ≤ M := by
  unfold oddSyracuseBadCountC
  exact (Finset.card_filter_le _ _).trans_eq (by rw [Nat.card_Icc]; omega)

lemma telescope_annular_step {c N0 X : ℕ} {X_t C_t C_m : ℝ}
    (hstep : ∀ Y : ℕ, X_t ≤ (Y : ℝ) →
      (oddSyracuseBadCountC c N0 Y : ℝ) ≤
        (oddSyracuseBadCountC c N0 (⌈(Y : ℝ) ^ (1 / α_stab)⌉₊ - 1) : ℝ) +
          (Y : ℝ) * (C_t * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) +
            C_m * pWinC c N0 ((Y : ℝ) ^ (1 / α_stab))))
    (hge : ∀ j : ℕ, j < 6 → X_t ≤ (ySeq X j : ℝ)) :
    (oddSyracuseBadCountC c N0 X : ℝ) ≤
      (oddSyracuseBadCountC c N0 (ySeq X 6) : ℝ) +
        ∑ j ∈ Finset.range 6, (ySeq X j : ℝ) *
          (C_t * (Real.log (ySeq X j : ℝ)) ^ (-(A : ℝ)) +
            C_m * pWinC c N0 ((ySeq X j : ℝ) ^ (1 / α_stab))) := by
  have haux : ∀ k : ℕ, k ≤ 6 →
      (oddSyracuseBadCountC c N0 X : ℝ) ≤
        (oddSyracuseBadCountC c N0 (ySeq X k) : ℝ) +
          ∑ j ∈ Finset.range k, (ySeq X j : ℝ) *
            (C_t * (Real.log (ySeq X j : ℝ)) ^ (-(A : ℝ)) +
              C_m * pWinC c N0 ((ySeq X j : ℝ) ^ (1 / α_stab))) := by
    intro k
    induction k with
    | zero => intro _; simp [ySeq]
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      have hs := hstep (ySeq X k) (hge k (by omega))
      rw [Finset.sum_range_succ]
      change (oddSyracuseBadCountC c N0 (ySeq X k) : ℝ) ≤
        (oddSyracuseBadCountC c N0 (ySeq X (k + 1)) : ℝ) + _ at hs
      linarith
  exact haux 6 le_rfl

/-- **Unconditional `0`-Axiom Widened Top-Transfer Theorem (`Finset.range 6` form, `PT #335`):**
reduces the trivial low-`n` tail from `2 * X^(-1/51)` (`PT #330`) to `2 * X^(-1/10)`. -/
theorem oddSyracuseBadRatioC_widened_top_transfer_range6_uncond {c : ℕ} (hc_odd : c % 2 = 1)
    (hc3 : c % 3 ≠ 0) (A : ℕ) (hA : 1 ≤ A) :
    ∃ X_w C_w C_mw : ℝ, 2 ≤ X_w ∧ 0 < C_w ∧ 0 < C_mw ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, X_w ≤ (X : ℝ) →
      oddSyracuseBadRatioC c N0 (X : ℝ) ≤
        2 * (X : ℝ) ^ (-(1 / 10 : ℝ)) + C_w * (Real.log (X : ℝ)) ^ (-(A : ℝ)) +
          C_mw * ∑ j ∈ Finset.range 6, pWinC c N0 ((ySeq X j : ℝ) ^ (1 / α_stab)) := by
  obtain ⟨X_t, C_t, C_m, hXt4, hCt, hCm, hstep⟩ :=
    oddSyracuseBadCountC_annular_step_uncond hc_odd hc3 A hA
  let X_w : ℝ := max ((2 : ℝ) ^ 200) (X_t ^ (20 / 17 : ℝ))
  let C_w : ℝ := 6 * C_t * (20 / 17 : ℝ) ^ A
  let C_mw : ℝ := C_m
  have hXw2 : 2 ≤ X_w := (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ 200).trans (le_max_left _ _)
  refine ⟨X_w, C_w, C_mw, hXw2, by positivity, hCm, fun N0 hN0 X hX => ?_⟩
  have hX200 : (2 : ℝ) ^ 200 ≤ (X : ℝ) := (le_max_left _ _).trans hX
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by linarith [hXw2.trans hX]
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hXt_le_17_20 : X_t ≤ (X : ℝ) ^ (17 / 20 : ℝ) := by
    have h1 : X_t = (X_t ^ (20 / 17 : ℝ)) ^ (17 / 20 : ℝ) := by
      rw [← Real.rpow_mul (by linarith)]; norm_num
    exact h1.le.trans (Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hX) (by norm_num))
  have hge_17_20 : ∀ j : ℕ, j ≤ 6 → (X : ℝ) ^ (17 / 20 : ℝ) ≤ (ySeq X j : ℝ) :=
    fun j hj => (ySeq_ge_rpow_17_20 hX200 j hj).2
  have htel := telescope_annular_step (A := A) (hstep N0 hN0)
    (fun j hj => hXt_le_17_20.trans (hge_17_20 j hj.le))
  have hlow_div : (oddSyracuseBadCountC c N0 (ySeq X 6) : ℝ) / (X : ℝ) ≤
      2 * (X : ℝ) ^ (-(1 / 10 : ℝ)) := by
    have h1 : (oddSyracuseBadCountC c N0 (ySeq X 6) : ℝ) / (X : ℝ) ≤ (ySeq X 6 : ℝ) / (X : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast oddSyracuseBadCountC_le_self c N0 (ySeq X 6))
        hX_pos.le
    have h2 : (ySeq X 6 : ℝ) / (X : ℝ) ≤ (X : ℝ) ^ (-(1 / 10 : ℝ)) := by
      calc (ySeq X 6 : ℝ) / (X : ℝ)
          ≤ (X : ℝ) ^ (9 / 10 : ℝ) / (X : ℝ) :=
            div_le_div_of_nonneg_right (ySeq_pow6_le_nine_tenths hX1) hX_pos.le
        _ = (X : ℝ) ^ (9 / 10 - 1 : ℝ) := (Real.rpow_sub_one hX_pos.ne' _).symm
        _ = (X : ℝ) ^ (-(1 / 10 : ℝ)) := by norm_num
    linarith [Real.rpow_nonneg hX_pos.le (-(1 / 10 : ℝ))]
  have hterm : ∀ j ∈ Finset.range 6,
      (ySeq X j : ℝ) / (X : ℝ) * (C_t * (Real.log (ySeq X j : ℝ)) ^ (-(A : ℝ)) +
        C_m * pWinC c N0 ((ySeq X j : ℝ) ^ (1 / α_stab))) ≤
      C_t * (20 / 17 : ℝ) ^ A * (Real.log (X : ℝ)) ^ (-(A : ℝ)) +
        C_m * pWinC c N0 ((ySeq X j : ℝ) ^ (1 / α_stab)) := fun j hj => by
    have hj6 : j ≤ 6 := (Finset.mem_range.mp hj).le
    have hratio_le : (ySeq X j : ℝ) / (X : ℝ) ≤ 1 :=
      (div_le_one hX_pos).mpr (ySeq_le_self hX1 j)
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
    have hlog_ge : (17 / 20 : ℝ) * Real.log (X : ℝ) ≤ Real.log (ySeq X j : ℝ) := by
      have h1 := Real.log_le_log (by positivity) (hge_17_20 j hj6)
      rwa [Real.log_rpow hX_pos] at h1
    have hlog_pow : (Real.log (ySeq X j : ℝ)) ^ (-(A : ℝ)) ≤
        (20 / 17 : ℝ) ^ A * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) hlogX_pos) hlog_ge
        (by simp : (-(A : ℝ)) ≤ 0)
      rw [Real.mul_rpow (by norm_num) hlogX_pos.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 17 / 20),
        Real.rpow_natCast, show ((17 / 20 : ℝ) ^ A)⁻¹ = (20 / 17 : ℝ) ^ A by
          rw [← inv_pow]; norm_num] at h1
      exact h1
    have hnn_rhs : 0 ≤ C_t * (Real.log (ySeq X j : ℝ)) ^ (-(A : ℝ)) +
        C_m * pWinC c N0 ((ySeq X j : ℝ) ^ (1 / α_stab)) :=
      add_nonneg (mul_nonneg hCt.le (Real.rpow_nonneg (by linarith) _))
        (mul_nonneg hCm.le (pWinC_nonneg _ _ _))
    calc (ySeq X j : ℝ) / (X : ℝ) * (C_t * (Real.log (ySeq X j : ℝ)) ^ (-(A : ℝ)) +
            C_m * pWinC c N0 ((ySeq X j : ℝ) ^ (1 / α_stab)))
        ≤ 1 * (C_t * (Real.log (ySeq X j : ℝ)) ^ (-(A : ℝ)) +
            C_m * pWinC c N0 ((ySeq X j : ℝ) ^ (1 / α_stab))) :=
          mul_le_mul_of_nonneg_right hratio_le hnn_rhs
      _ = C_t * (Real.log (ySeq X j : ℝ)) ^ (-(A : ℝ)) +
            C_m * pWinC c N0 ((ySeq X j : ℝ) ^ (1 / α_stab)) := one_mul _
      _ ≤ C_t * ((20 / 17 : ℝ) ^ A * (Real.log (X : ℝ)) ^ (-(A : ℝ))) +
            C_m * pWinC c N0 ((ySeq X j : ℝ) ^ (1 / α_stab)) :=
          add_le_add (mul_le_mul_of_nonneg_left hlog_pow hCt.le) le_rfl
      _ = C_t * (20 / 17 : ℝ) ^ A * (Real.log (X : ℝ)) ^ (-(A : ℝ)) +
            C_m * pWinC c N0 ((ySeq X j : ℝ) ^ (1 / α_stab)) := by ring
  unfold oddSyracuseBadRatioC; rw [Nat.floor_natCast]
  have hdiv := div_le_div_of_nonneg_right htel hX_pos.le
  rw [add_div, Finset.sum_div] at hdiv
  have hsum_eq : ∑ j ∈ Finset.range 6, (ySeq X j : ℝ) *
      (C_t * (Real.log (ySeq X j : ℝ)) ^ (-(A : ℝ)) +
        C_m * pWinC c N0 ((ySeq X j : ℝ) ^ (1 / α_stab))) / (X : ℝ) =
      ∑ j ∈ Finset.range 6, (ySeq X j : ℝ) / (X : ℝ) *
        (C_t * (Real.log (ySeq X j : ℝ)) ^ (-(A : ℝ)) +
          C_m * pWinC c N0 ((ySeq X j : ℝ) ^ (1 / α_stab))) :=
    Finset.sum_congr rfl fun _ _ => mul_div_right_comm _ _ _
  rw [hsum_eq] at hdiv
  have hsum_le : ∑ j ∈ Finset.range 6, (ySeq X j : ℝ) / (X : ℝ) *
      (C_t * (Real.log (ySeq X j : ℝ)) ^ (-(A : ℝ)) +
        C_m * pWinC c N0 ((ySeq X j : ℝ) ^ (1 / α_stab))) ≤
      C_w * (Real.log (X : ℝ)) ^ (-(A : ℝ)) +
        C_mw * ∑ j ∈ Finset.range 6, pWinC c N0 ((ySeq X j : ℝ) ^ (1 / α_stab)) :=
    (Finset.sum_le_sum hterm).trans_eq (by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum]; dsimp only [C_w, C_mw]; push_cast; ring)
  linarith

/-- **Unconditional `0`-Axiom Widened Top-Transfer Theorem (`Finset ℝ` form, `PT #335`):**
eliminates the `2 * X^(-1/51)` tail of `PT #330` down to `2 * X^(-1/10)` with at most `6`
dyadic/annular evaluation points `y ∈ ys`, each satisfying `X^(4/5) ≤ y ≤ X`. -/
theorem oddSyracuseBadRatioC_widened_top_transfer_uncond {c : ℕ} (hc_odd : c % 2 = 1)
    (hc3 : c % 3 ≠ 0) (A : ℕ) (hA : 1 ≤ A) :
    ∃ X_w C_w C_mw : ℝ, 2 ≤ X_w ∧ 0 < C_w ∧ 0 < C_mw ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, X_w ≤ (X : ℝ) →
      ∃ ys : Finset ℝ, ys.card ≤ 6 ∧ (∀ y ∈ ys, (X : ℝ) ^ (4 / 5 : ℝ) ≤ y ∧ y ≤ (X : ℝ)) ∧
        oddSyracuseBadRatioC c N0 (X : ℝ) ≤
          2 * (X : ℝ) ^ (-(1 / 10 : ℝ)) + C_w * (Real.log (X : ℝ)) ^ (-(A : ℝ)) +
            C_mw * ∑ y ∈ ys, pWinC c N0 y := by
  obtain ⟨X_w0, C_w, C_mw, hXw2, hCw, hCmw, hbd⟩ :=
    oddSyracuseBadRatioC_widened_top_transfer_range6_uncond hc_odd hc3 A hA
  let X_w : ℝ := max X_w0 ((2 : ℝ) ^ 200)
  refine ⟨X_w, C_w, C_mw, hXw2.trans (le_max_left _ _), hCw, hCmw, fun N0 hN0 X hX => ?_⟩
  have hX0 : X_w0 ≤ (X : ℝ) := (le_max_left _ _).trans hX
  have hX200 : (2 : ℝ) ^ 200 ≤ (X : ℝ) := (le_max_right _ _).trans hX
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := (by norm_num : (1 : ℝ) ≤ (2 : ℝ) ^ 200).trans hX200
  let f : ℕ → ℝ := fun j => (ySeq X j : ℝ) ^ (1 / α_stab)
  let ys : Finset ℝ := (Finset.range 6).image f
  have h4_le_y : ∀ j : ℕ, j ≤ 6 → (4 : ℝ) ≤ (ySeq X j : ℝ) := fun j hj => by
    have h4 : (4 : ℝ) ≤ (X : ℝ) ^ (17 / 20 : ℝ) := calc
      (4 : ℝ) ≤ (2 : ℝ) ^ (170 : ℝ) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = ((2 : ℝ) ^ (200 : ℝ)) ^ (17 / 20 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (X : ℝ) ^ (17 / 20 : ℝ) :=
          Real.rpow_le_rpow (by positivity)
            (by simpa [Real.rpow_natCast] using hX200) (by norm_num)
    exact h4.trans (ySeq_ge_rpow_17_20 hX200 j hj).2
  have hstep_dec : ∀ j : ℕ, j < 6 → (ySeq X (j + 1) : ℝ) < (ySeq X j : ℝ) :=
    fun j hj => ySeq_step_lt (by linarith [h4_le_y j hj.le])
  have hy_strict : ∀ i j : ℕ, i < j → j < 6 → (ySeq X j : ℝ) < (ySeq X i : ℝ) := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hEq : i = j
      · subst hEq; exact hstep_dec i (by omega)
      · exact (hstep_dec j (by omega)).trans (ih (by omega) (by omega))
  have hinj : Set.InjOn f ((Finset.range 6 : Finset ℕ) : Set ℕ) := by
    intro i hi j hj heq
    have hi6 : i < 6 := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    have hj6 : j < 6 := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    rcases lt_trichotomy i j with hlt | hEq | hgt
    · have hflt : f j < f i := Real.rpow_lt_rpow (Nat.cast_nonneg _)
        (hy_strict i j hlt hj6) (by rw [one_div_alpha_stab_eq]; norm_num)
      linarith
    · exact hEq
    · have hflt : f i < f j := Real.rpow_lt_rpow (Nat.cast_nonneg _)
        (hy_strict j i hgt hi6) (by rw [one_div_alpha_stab_eq]; norm_num)
      linarith
  have hsum_eq : ∑ y ∈ ys, pWinC c N0 y = ∑ j ∈ Finset.range 6, pWinC c N0 (f j) :=
    Finset.sum_image hinj
  refine ⟨ys, (Finset.card_image_le).trans_eq (Finset.card_range 6), fun y hy => ?_, ?_⟩
  · rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hj6 : j ≤ 6 := (Finset.mem_range.mp hj).le
    refine ⟨?_, ?_⟩
    · calc (X : ℝ) ^ (4 / 5 : ℝ)
          ≤ (X : ℝ) ^ (5 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        _ = ((X : ℝ) ^ (17 / 20 : ℝ)) ^ (1 / α_stab) := by
            rw [← Real.rpow_mul (by linarith), one_div_alpha_stab_eq]; norm_num
        _ ≤ (ySeq X j : ℝ) ^ (1 / α_stab) :=
            Real.rpow_le_rpow (by positivity) (ySeq_ge_rpow_17_20 hX200 j hj6).2
              (by rw [one_div_alpha_stab_eq]; norm_num)
    · calc (ySeq X j : ℝ) ^ (1 / α_stab)
          ≤ (X : ℝ) ^ (1 / α_stab) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (ySeq_le_self hX1 j)
              (by rw [one_div_alpha_stab_eq]; norm_num)
        _ ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by rw [one_div_alpha_stab_eq]; norm_num)
        _ = (X : ℝ) := Real.rpow_one _
  · rw [hsum_eq]; exact hbd N0 hN0 X hX0

/-- **Principal Declaration (`PT #335`, Unconditional Widened Top-Transfer):** bundles
`oddSyracuseBadRatioC_widened_top_transfer_uncond`, the exact rational certificate
`50^6 * 10 < 51^6 * 9`, non-vacuity and `3x+5` foil witnesses, and the honest closure flag. -/
theorem odd_c_widened_top_transfer_core :
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 → ∀ A : ℕ, 1 ≤ A →
      ∃ X_w C_w C_mw : ℝ, 2 ≤ X_w ∧ 0 < C_w ∧ 0 < C_mw ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, X_w ≤ (X : ℝ) →
        ∃ ys : Finset ℝ, ys.card ≤ 6 ∧ (∀ y ∈ ys, (X : ℝ) ^ (4 / 5 : ℝ) ≤ y ∧ y ≤ (X : ℝ)) ∧
          oddSyracuseBadRatioC c N0 (X : ℝ) ≤
            2 * (X : ℝ) ^ (-(1 / 10 : ℝ)) + C_w * (Real.log (X : ℝ)) ^ (-(A : ℝ)) +
              C_mw * ∑ y ∈ ys, pWinC c N0 y) ∧
    ((50 : ℕ) ^ 6 * 10 < 51 ^ 6 * 9) ∧
    ((1 : ℕ) % 2 = 1 ∧ (1 : ℕ) % 3 ≠ 0 ∧
      PostTaoBridge.OddCFixedFloorCheckpointCore.collatzOrbitMinC 5 19 = 19 ∧
      PostTaoBridge.OddCFixedFloorCheckpointCore.collatzOrbitMinC 5 23 = 23 ∧
      0 < Real.log (4 / 3)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun hc hc3 A hA => oddSyracuseBadRatioC_widened_top_transfer_uncond hc hc3 A hA,
    fifty_fiftyone_pow6_lt_nine_tenths_nat,
    ⟨by decide, by decide,
      PostTaoBridge.OddCLogAveragingPassOptBase.collatzOrbitMinC_five_nineteen,
      PostTaoBridge.OddCLogAveragingPassOptBase.collatzOrbitMinC_five_twentythree,
      Real.log_pos (by norm_num)⟩, ⟨false, rfl⟩⟩

end
end PostTaoBridge.OddCWidenedTopTransferCore

/- APAF Bioinformatics | OddCWidenedTopTransferCore.lean | Approved | 2026-12-30 -/
