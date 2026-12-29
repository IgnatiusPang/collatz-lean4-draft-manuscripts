/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PostTaoBridge.OddCFixedFloorCheckpointCore
import PostTaoBridge.OddCAllTauStretchedExpNatDensityRateCore
import PostTaoBridge.OddCCeilingAndEscapeBridgeBase
import PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityBase
import PostTaoBridge.OddCBasinDensityAndLundbergTwoPincerCore

/-!
# Odd-`c` Fixed-Barrier Power-Saving Natural-Density Bounds (`PT #324`, Track `E2`)

Verified odd-`c` formalisation and generalisation of Hiroyuki Nashida's uniform fixed-barrier power-saving natural-density
upper bound (`doi:10.5281/zenodo.22986670`, `c = 1`, `c' ≈ 3.5 × 10^-6`) to **all odd `c ≥ 1`
with `3 ∤ c`**, with zero `PT #298` imports, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides, and zero `MeasureTheory` imports.

Category: verified odd-`c` formalisation (honestly framed as an odd-`c` Lean 4 formalisation
of existing fixed-barrier power-saving ideas, not novel mathematics where already covered by
Nashida `22986677`, Shaik `7290240`, and GGM `2111.06170`).
Attribution: **Hiroyuki Nashida** (`doi:10.5281/zenodo.22986670`, `doi:10.5281/zenodo.22986677`),
**Idris Ali Shaik** (`SSRN 7290240`, `doi:10.2139/ssrn.7290240`, `aiXiv:2610.02411`),
**Felipe Gonçalves, Rachel Greenfeld, & José Madrid** (`arXiv:2111.06170`), **Naoufal El Jaouhari**
(`doi:10.5281/zenodo.23377671`, `doi:10.5281/zenodo.24143728`), **Lech Mazur** (`aiXiv:2609.01706`,
ProofAtlas / `Erdos1135`), **Jaan Allikvere** (`doi:10.5281/zenodo.21499244`), **Hexagon** (`2612.09277`),
**`rStation` (`collatz_10`)**, and **Maxwell Siegel & Rory O'Dwyer** (`arXiv:2609.33018`).
Scope: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
-/

namespace PostTaoBridge.OddCFixedBarrierPowerSavingCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCAllTauStretchedExpNatDensityRateCore
open PostTaoBridge.OddCCeilingAndEscapeBridgeBase
open PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityBase
open PostTaoBridge.OddCBasinDensityAndLundbergTwoPincerCore

/-! ## 1. Explicit Constants, Thresholds, & Survivor-Set Definitions -/

/-- Universal power-saving exponent `c' = 2^(-17) = 1 / 131072 ≈ 7.62939453125 × 10^(-6)`. -/
noncomputable def cPrimeE2 : ℝ := (2 : ℝ) ^ (-17 : ℤ)

/-- Minimum log-barrier `m0MinE2 c = max (33^2 * 2^22) (32 * (Nat.log 2 c + 5))`. -/
def m0MinE2 (c : ℕ) : ℕ := max (1089 * 2 ^ 22) (32 * (Nat.log 2 c + 5))

/-- Explicit barrier threshold `M0E2 c = 2 ^ m0MinE2 c + 1`. -/
def M0E2 (c : ℕ) : ℕ := 2 ^ m0MinE2 c + 1

/-- Explicit prefactor `KConstE2 c = max 16 ((M0E2 c : ℝ) ^ cPrimeE2)`. -/
noncomputable def KConstE2 (c : ℕ) : ℝ := max 16 ((M0E2 c : ℝ) ^ cPrimeE2)

/-- Checkpoint depth parameter `q(m₀) = ⌊√(m₀ / 2^22)⌋`. -/
def qOfM0 (m₀ : ℕ) : ℕ := Nat.sqrt (m₀ / 2 ^ 22)

/-- Dyadic shell cutoff `K_cut(M) = 2 ^ qOfM0 (Nat.log 2 (M - 1))`. -/
def kCutOfM (M : ℕ) : ℕ := 2 ^ qOfM0 (Nat.log 2 (M - 1))

/-- Fixed-barrier survivor set `{y ≥ 1 | ¬ LandsBelowC c M y}`. -/
def fixedBarrierSurvSetC (c M : ℕ) : Set ℕ := {y : ℕ | 1 ≤ y ∧ ¬ LandsBelowC c M y}

/-- Shaik-Mazur-Nashida endpoint-transport contract replacing per-step checkpoint inflation
    by `1 + ε k` with `ε ≥ 0` summable (explicitly guarded against empty `Finset.Icc`). -/
def UniformPushforwardNonInflationC (c M₀ : ℕ) (ε : ℕ → ℝ) : Prop :=
  (∀ m : ℕ, 0 ≤ ε m) ∧ Summable ε ∧
  ∀ M : ℕ, M₀ ≤ M → ∀ k : ℕ, kCutOfM M < k →
    ∃ (j_hi : ℕ) (hlo : Nat.log 2 (M - 1) ≤ j_hi), j_hi < k ∧
      dyadicShellDensity (fixedBarrierSurvSetC c M) k ≤
        (1 + ε k) * (Finset.Icc (Nat.log 2 (M - 1)) j_hi).sup'
          (Finset.nonempty_Icc.mpr hlo) (fun j => dyadicShellDensity (fixedBarrierSurvSetC c M) j)

/-! ## 2. Basic Properties, Equivalence, & Pure-`Nat` Checkpoint Guards -/

lemma cPrimeE2_eq_inv : cPrimeE2 = ((2 ^ 17 : ℕ) : ℝ)⁻¹ := by unfold cPrimeE2; norm_num
lemma cPrimeE2_pos : 0 < cPrimeE2 := by rw [cPrimeE2_eq_inv]; positivity
lemma cPrimeE2_lt_one : cPrimeE2 < 1 := by rw [cPrimeE2_eq_inv]; norm_num
lemma two_le_M0E2 (c : ℕ) : 2 ≤ M0E2 c := by
  unfold M0E2; have := Nat.one_le_pow (m0MinE2 c) 2 (by decide); omega
lemma KConstE2_ge_16 (c : ℕ) : 16 ≤ KConstE2 c := le_max_left _ _
lemma KConstE2_pos (c : ℕ) : 0 < KConstE2 c := lt_of_lt_of_le (by norm_num) (KConstE2_ge_16 c)

lemma m0MinE2_le_log_pred {c M : ℕ} (hM : M0E2 c ≤ M) : m0MinE2 c ≤ Nat.log 2 (M - 1) := by
  have hpow : 2 ^ m0MinE2 c ≤ M - 1 := by unfold M0E2 at hM; omega
  exact (Nat.le_log_iff_pow_le (by decide : 1 < 2)
    (by have := Nat.one_le_pow (m0MinE2 c) 2 (by decide); omega)).mpr hpow

/-- Equivalence of `¬ LandsBelowC c M y` with `M ≤ collatzOrbitMinC c y`, strict inclusion in
    `collatzExceptionalSetC`, and emptiness of `fixedBarrierSurvSetC c M` strictly below `M`. -/
theorem fixedBarrierSurvSetC_eq_exceptional_below (c M : ℕ) :
    (∀ y : ℕ, 1 ≤ y → (¬ LandsBelowC c M y ↔ M ≤ collatzOrbitMinC c y)) ∧
    (2 ≤ M →
      let m₀ := Nat.log 2 (M - 1)
      2 ^ m₀ ≤ M - 1 ∧ M - 1 < M ∧ M ≤ 2 ^ (m₀ + 1) ∧
      fixedBarrierSurvSetC c M ⊆ collatzExceptionalSetC c (fun _ => ((2 ^ m₀ : ℕ) : ℝ)) ∧
      (∀ k : ℕ, k < m₀ → dyadicShellDensity (fixedBarrierSurvSetC c M) k = 0)) ∧
    (∀ y : ℕ, 1 ≤ y → y < M → y ∉ fixedBarrierSurvSetC c M) := by
  have hequiv : ∀ y : ℕ, 1 ≤ y → (¬ LandsBelowC c M y ↔ M ≤ collatzOrbitMinC c y) := fun y _ =>
    ⟨fun hnot => le_csInf ⟨y, 0, rfl⟩ fun _ ⟨t, ht⟩ =>
        ht ▸ Nat.not_lt.mp fun hlt => hnot ⟨t, hlt⟩,
     fun hle ⟨t, ht⟩ => not_lt_of_ge (hle.trans (collatzOrbitMinC_le_iterate c y t)) ht⟩
  refine ⟨hequiv, fun hM => ?_, fun y _ hyM hmem => hmem.2 ⟨0, by simpa using hyM⟩⟩
  set m₀ := Nat.log 2 (M - 1)
  have h2m0_le : 2 ^ m₀ ≤ M - 1 := Nat.pow_log_le_self 2 (by omega)
  have hM_le : M ≤ 2 ^ (m₀ + 1) := by
    have hlt : M - 1 < 2 ^ (m₀ + 1) := by
      simpa only [m₀] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (M - 1)
    omega
  refine ⟨h2m0_le, by omega, hM_le, fun y hy => ⟨hy.1, ?_⟩, fun k hk => ?_⟩
  · have hmin : M ≤ collatzOrbitMinC c y := (hequiv y hy.1).mp hy.2
    dsimp only; exact_mod_cast (by omega : 2 ^ m₀ < collatzOrbitMinC c y)
  · have hempty : dyadicShell (fixedBarrierSurvSetC c M) k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      rw [dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hy
      have hpow : 2 ^ (k + 1) ≤ 2 ^ m₀ := Nat.pow_le_pow_right (by decide) (by omega)
      exact hy.2.2 ⟨0, by simpa using (by omega : y < M)⟩
    simp [dyadicShellDensity, hempty]

/-- Pure-`Nat` checkpoint elimination inequalities for `m₀ ≥ 1089 * 2^22` (`q ≥ 33`). -/
theorem checkpoint_elimination_nat_guards {m₀ : ℕ} (hm₀ : 1089 * 2 ^ 22 ≤ m₀) :
    let q := qOfM0 m₀
    33 ≤ q ∧ q ^ 2 ≤ m₀ / 2 ^ 22 ∧
    9 ^ (7 * q) * 2 ^ q ≤ 10 ^ (7 * q) * m₀ ∧
    (2 ^ 15 * (2 ^ q + 1) ^ 2) ^ (7 * q) ≤ 2 ^ (m₀ / 2 ^ 17) ∧
    (2 : ℝ) ^ ((m₀ / 2 ^ 17 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 17 : ℕ) : ℝ)) := by
  intro q
  have hdiv_ge : 33 ^ 2 ≤ m₀ / 2 ^ 22 := by
    have : 1089 ≤ m₀ / 2 ^ 22 := (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 22)).mpr hm₀; omega
  have hq33 : 33 ≤ q := Nat.le_sqrt.mpr hdiv_ge
  have hq_sq : q ^ 2 ≤ m₀ / 2 ^ 22 := by
    change (Nat.sqrt (m₀ / 2 ^ 22)) ^ 2 ≤ m₀ / 2 ^ 22; rw [sq]; exact Nat.sqrt_le _
  have hguard : 9 ^ (7 * q) * 2 ^ q ≤ 10 ^ (7 * q) * m₀ := by
    have hpow := Nat.pow_le_pow_left (by decide : 9 ^ 7 * 2 ≤ 10 ^ 7) q
    rw [mul_pow, ← pow_mul, ← pow_mul] at hpow
    exact hpow.trans (Nat.le_mul_of_pos_right _ (by omega : 1 ≤ m₀))
  have hpref : (2 ^ 15 * (2 ^ q + 1) ^ 2) ^ (7 * q) ≤ 2 ^ (m₀ / 2 ^ 17) := by
    have hK1 : 2 ^ q + 1 ≤ 2 ^ (q + 1) := by
      have := Nat.one_le_pow q 2 (by decide); rw [pow_succ]; omega
    have hbase : 2 ^ 15 * (2 ^ q + 1) ^ 2 ≤ 2 ^ (2 * q + 17) :=
      calc 2 ^ 15 * (2 ^ q + 1) ^ 2
          ≤ 2 ^ 15 * (2 ^ (q + 1)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK1 2)
        _ = 2 ^ 15 * 2 ^ (2 * q + 2) := by rw [← pow_mul]; congr 2; ring
        _ = 2 ^ (2 * q + 17) := by rw [← pow_add]; congr 1; omega
    have h32 : 32 * (m₀ / 2 ^ 22) ≤ m₀ / 2 ^ 17 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 17)]
      calc 32 * (m₀ / 2 ^ 22) * 2 ^ 17 = m₀ / 2 ^ 22 * (32 * 2 ^ 17) := by ring
        _ = m₀ / 2 ^ 22 * 2 ^ 22 := by norm_num
        _ ≤ m₀ := Nat.div_mul_le_self m₀ (2 ^ 22)
    have hexp : (2 * q + 17) * (7 * q) ≤ m₀ / 2 ^ 17 :=
      calc (2 * q + 17) * (7 * q) = 14 * q ^ 2 + 119 * q := by ring
        _ ≤ 32 * q ^ 2 := by nlinarith
        _ ≤ 32 * (m₀ / 2 ^ 22) := Nat.mul_le_mul_left 32 hq_sq
        _ ≤ m₀ / 2 ^ 17 := h32
    calc (2 ^ 15 * (2 ^ q + 1) ^ 2) ^ (7 * q)
        ≤ (2 ^ (2 * q + 17)) ^ (7 * q) := Nat.pow_le_pow_left hbase (7 * q)
      _ = 2 ^ ((2 * q + 17) * (7 * q)) := by rw [← pow_mul]
      _ ≤ 2 ^ (m₀ / 2 ^ 17) := Nat.pow_le_pow_right (by decide) hexp
  have hexp_half : (2 : ℝ) ^ ((m₀ / 2 ^ 17 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 17 : ℕ) : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hdiv_le : ((m₀ / 2 ^ 17 : ℕ) : ℝ) ≤ (m₀ : ℝ) / ((2 ^ 17 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((2 ^ 17 : ℕ) : ℝ))]
      exact_mod_cast Nat.div_mul_le_self m₀ (2 ^ 17)
    have h216 : ((2 ^ 17 : ℕ) : ℝ) = 2 * ((2 ^ 16 : ℕ) : ℝ) := by norm_num
    linarith [hdiv_le, h216]
  exact ⟨hq33, hq_sq, hguard, hpref, hexp_half⟩

private lemma poly_mul_pow22_lt_two_pow : ∀ {q : ℕ}, 33 ≤ q → (q + 1) ^ 2 * 2 ^ 22 < 2 ^ q := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hsq : (k + 2) ^ 2 ≤ 2 * (k + 1) ^ 2 := by nlinarith
    calc (k + 1 + 1) ^ 2 * 2 ^ 22 = (k + 2) ^ 2 * 2 ^ 22 := by ring
      _ ≤ 2 * (k + 1) ^ 2 * 2 ^ 22 := Nat.mul_le_mul_right _ hsq
      _ = 2 * ((k + 1) ^ 2 * 2 ^ 22) := by ring
      _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 ^ (k + 1) := by rw [pow_succ']

/-- **Strict Non-Vacuity Lemma (`m_lt_two_pow_kCutOfM`):** for every `M ≥ M0E2 c`,
    `M < 2 ^ kCutOfM M`, so `[M, 2 ^ (kCutOfM M + 1))` is strictly non-empty right from `M0E2 c`. -/
theorem m_lt_two_pow_kCutOfM {c M : ℕ} (hM : M0E2 c ≤ M) : M < 2 ^ kCutOfM M := by
  set m₀ := Nat.log 2 (M - 1)
  set q := qOfM0 m₀
  have hm₀_ge : 1089 * 2 ^ 22 ≤ m₀ := le_trans (le_max_left _ _) (m0MinE2_le_log_pred hM)
  have hq33 : 33 ≤ q := (checkpoint_elimination_nat_guards hm₀_ge).1
  have hdiv_lt : m₀ / 2 ^ 22 < (q + 1) ^ 2 := by
    change m₀ / 2 ^ 22 < (Nat.sqrt (m₀ / 2 ^ 22) + 1) ^ 2; rw [sq]; exact Nat.lt_succ_sqrt _
  have hm0_lt : m₀ < (q + 1) ^ 2 * 2 ^ 22 := by
    have := Nat.div_add_mod m₀ (2 ^ 22)
    have := Nat.mod_lt m₀ (by decide : 0 < 2 ^ 22); nlinarith
  have hm0_succ_lt : m₀ + 1 < kCutOfM M := by
    have hlt : m₀ < 2 ^ q := lt_trans hm0_lt (poly_mul_pow22_lt_two_pow hq33)
    exact lt_of_le_of_lt (Nat.succ_le_of_lt hm0_lt) (poly_mul_pow22_lt_two_pow hq33)
  have hM_le : M ≤ 2 ^ (m₀ + 1) := by
    have hlt : M - 1 < 2 ^ (m₀ + 1) := by
      simpa only [m₀] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (M - 1)
    omega
  exact lt_of_le_of_lt hM_le (Nat.pow_lt_pow_right (by decide : 1 < 2) hm0_succ_lt)

/-! ## 3. Shared Shell-to-`natDensity` Helper & Theorem S1 (Unconditional) -/

private lemma shell_bound_to_natDensity_bound (S : Set ℕ) {L N : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (hN : 1 ≤ N) (hLN : Nat.log 2 N ≤ L)
    (hshell : ∀ k : ℕ, k ≤ L → dyadicShellDensity S k ≤ B) :
    natDensity S N ≤ 2 * B := by
  set kN := Nat.log 2 N
  have hN_lt : N + 1 ≤ 2 ^ (kN + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have hsub : (Finset.Ico 1 (N + 1)).filter (· ∈ S) ⊆
      (Finset.range (kN + 1)).biUnion (fun k => dyadicShell S k) := fun y hy => by
    rw [Finset.mem_filter] at hy
    have hI : y ∈ Finset.Ico 1 (2 ^ (kN + 1)) := Finset.Ico_subset_Ico_right hN_lt hy.1
    rw [ico_one_two_pow_eq_dyadic_biUnion, Finset.mem_biUnion] at hI
    obtain ⟨k, hk, hky⟩ := hI
    exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨hky, hy.2⟩⟩
  have hcard : (natCount S N : ℝ) ≤ ∑ k ∈ Finset.range (kN + 1), ((dyadicShell S k).card : ℝ) := by
    unfold natCount; exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum_pow : ∑ k ∈ Finset.range (kN + 1), (2 : ℝ) ^ k ≤ 2 * (2 : ℝ) ^ kN := by
    have hnat : ∀ t : ℕ, ∑ k ∈ Finset.range (t + 1), 2 ^ k < 2 ^ (t + 1) := fun t => by
      induction t with
      | zero => decide
      | succ t ih => rw [Finset.sum_range_succ, pow_succ]; omega
    exact_mod_cast (by have := hnat kN; rw [pow_succ'] at this; omega :
      ∑ k ∈ Finset.range (kN + 1), 2 ^ k ≤ 2 * 2 ^ kN)
  have hpow_le_N : (2 : ℝ) ^ kN ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  unfold natDensity; rw [div_le_iff₀ (by exact_mod_cast hN : (0 : ℝ) < (N : ℝ))]
  calc (natCount S N : ℝ)
      ≤ ∑ k ∈ Finset.range (kN + 1), ((dyadicShell S k).card : ℝ) := hcard
    _ ≤ ∑ k ∈ Finset.range (kN + 1), B * (2 : ℝ) ^ k :=
        Finset.sum_le_sum fun k hk =>
          (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mp
            (hshell k (by have := Finset.mem_range.mp hk; omega))
    _ = B * ∑ k ∈ Finset.range (kN + 1), (2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ B * (2 * (2 : ℝ) ^ kN) := mul_le_mul_of_nonneg_left hsum_pow hB
    _ = 2 * B * (2 : ℝ) ^ kN := by ring
    _ ≤ 2 * B * (N : ℝ) := mul_le_mul_of_nonneg_left hpow_le_N (by linarith)

private lemma shell_density_bound_le_kCut {c M : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hM : M0E2 c ≤ M) {k : ℕ} (hk : k ≤ kCutOfM M) :
    dyadicShellDensity (fixedBarrierSurvSetC c M) k ≤ 8 * (M : ℝ) ^ (-cPrimeE2) := by
  set m₀ := Nat.log 2 (M - 1)
  set q := qOfM0 m₀
  set K := kCutOfM M
  set r := 7 * q - 1
  have hm₀_min : m0MinE2 c ≤ m₀ := m0MinE2_le_log_pred hM
  have hm₀_big : 1089 * 2 ^ 22 ≤ m₀ := le_trans (le_max_left _ _) hm₀_min
  have hg := checkpoint_elimination_nat_guards hm₀_big
  have hr1 : r + 1 = 7 * q := by have := hg.1; omega
  have hc_m₀ : 16 * c ≤ 2 ^ (m₀ / 32) := by
    have hlog : Nat.log 2 c + 5 ≤ m₀ / 32 := by have := le_trans (le_max_right _ _) hm₀_min; omega
    calc 16 * c ≤ 2 ^ 4 * 2 ^ (Nat.log 2 c + 1) :=
          Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) c).le
      _ = 2 ^ (Nat.log 2 c + 5) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (m₀ / 32) := Nat.pow_le_pow_right (by decide) hlog
  have hM2 : 2 ≤ M := le_trans (two_le_M0E2 c) hM
  have hsub_exc := (fixedBarrierSurvSetC_eq_exceptional_below c M).2.1 hM2
  have hdens_sub : dyadicShellDensity (fixedBarrierSurvSetC c M) k ≤
      dyadicShellDensity (collatzExceptionalSetC c (fun _ => ((2 ^ m₀ : ℕ) : ℝ))) k := by
    unfold dyadicShellDensity
    exact div_le_div_of_nonneg_right (by
      exact_mod_cast Finset.card_le_card fun y hy => by
        rw [dyadicShell, Finset.mem_filter] at hy ⊢; exact ⟨hy.1, hsub_exc.2.2.2.1 hy.2⟩)
      (by positivity)
  set C_fac : ℝ := ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1)
  set ρ_fac : ℝ := (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ))
  have hlift := even_to_odd_fixed_floor_dyadic_lift_odd_c c m₀ k C_fac ρ_fac
    (by positivity) (by positivity) fun m hm =>
      odd_fixed_floor_checkpoint_hierarchy_odd_c hc hc3 r K m₀ m (by omega) hc_m₀
        (hm.trans hk) (by
          calc 9 ^ (r + 1) * m ≤ 9 ^ (r + 1) * K := Nat.mul_le_mul_left _ (hm.trans hk)
            _ = 9 ^ (7 * q) * 2 ^ q := by rw [hr1]; rfl
            _ ≤ 10 ^ (7 * q) * m₀ := hg.2.2.1
            _ = 10 ^ (r + 1) * m₀ := by rw [hr1])
  have hC_le : C_fac ≤ (2 : ℝ) ^ ((m₀ / 2 ^ 17 : ℕ) : ℝ) := by
    have hR : (((2 ^ 15 * (2 ^ q + 1) ^ 2) ^ (7 * q) : ℕ) : ℝ) ≤
        ((2 ^ (m₀ / 2 ^ 17) : ℕ) : ℝ) := by exact_mod_cast hg.2.2.2.1
    have hl : C_fac = (((2 ^ 15 * (2 ^ q + 1) ^ 2) ^ (7 * q) : ℕ) : ℝ) := by
      dsimp only [C_fac, K, kCutOfM]; rw [hr1]; push_cast; norm_num; rfl
    have hr : ((2 ^ (m₀ / 2 ^ 17) : ℕ) : ℝ) = (2 : ℝ) ^ ((m₀ / 2 ^ 17 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    exact hl.symm ▸ (hR.trans_eq hr)
  have hCρ : C_fac * ρ_fac ≤ (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 17 : ℕ) : ℝ)) :=
    (mul_le_mul_of_nonneg_right hC_le (by positivity)).trans hg.2.2.2.2
  have hM_cmp : (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 17 : ℕ) : ℝ)) ≤ 2 * (M : ℝ) ^ (-cPrimeE2) := by
    have hM_le_pow : (M : ℝ) ≤ (2 : ℝ) ^ ((m₀ + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hsub_exc.2.2.1
    have hpow_neg : ((2 : ℝ) ^ ((m₀ + 1 : ℕ) : ℝ)) ^ (-cPrimeE2) ≤ (M : ℝ) ^ (-cPrimeE2) :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < M by omega))
        hM_le_pow (by linarith [cPrimeE2_pos])
    have heq : (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 17 : ℕ) : ℝ)) =
        (2 : ℝ) ^ cPrimeE2 * ((2 : ℝ) ^ ((m₀ + 1 : ℕ) : ℝ)) ^ (-cPrimeE2) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), cPrimeE2_eq_inv]
      congr 1; push_cast; ring
    have h2c : (2 : ℝ) ^ cPrimeE2 ≤ 2 := by
      conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) cPrimeE2_lt_one.le
    rw [heq]
    calc (2 : ℝ) ^ cPrimeE2 * ((2 : ℝ) ^ ((m₀ + 1 : ℕ) : ℝ)) ^ (-cPrimeE2)
        ≤ 2 * ((2 : ℝ) ^ ((m₀ + 1 : ℕ) : ℝ)) ^ (-cPrimeE2) :=
          mul_le_mul_of_nonneg_right h2c (by positivity)
      _ ≤ 2 * (M : ℝ) ^ (-cPrimeE2) := mul_le_mul_of_nonneg_left hpow_neg (by norm_num)
  linarith [hdens_sub.trans hlift, hCρ, hM_cmp]

private lemma small_barrier_natDensity_bound (c M N : ℕ) (hM1 : 1 ≤ M) (hMlt : M < M0E2 c) :
    natDensity (fixedBarrierSurvSetC c M) N ≤ KConstE2 c * (M : ℝ) ^ (-cPrimeE2) := by
  have hM0_pos : (0 : ℝ) < (M0E2 c : ℝ) := by
    exact_mod_cast (show 0 < M0E2 c by have := two_le_M0E2 c; omega)
  have hneg : (M0E2 c : ℝ) ^ (-cPrimeE2) ≤ (M : ℝ) ^ (-cPrimeE2) :=
    Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hM1) (by exact_mod_cast hMlt.le)
      (by linarith [cPrimeE2_pos])
  calc natDensity (fixedBarrierSurvSetC c M) N ≤ 1 := (natDensity_bounds _ N).2
    _ = (M0E2 c : ℝ) ^ cPrimeE2 * (M0E2 c : ℝ) ^ (-cPrimeE2) := by
        rw [← Real.rpow_add hM0_pos, add_neg_cancel, Real.rpow_zero]
    _ ≤ KConstE2 c * (M : ℝ) ^ (-cPrimeE2) :=
        mul_le_mul (le_max_right _ _) hneg (by positivity) (KConstE2_pos c).le

/-- **Theorem S1 (`odd_c_fixed_barrier_power_saving_superexp`, unconditional, zero `PT #298`):**
    for every odd `c ≥ 1` (`3 ∤ c`), every barrier `M ≥ 1`, and every endpoint `N ≥ 1` satisfying
    `M0E2 c ≤ M → N < 2 ^ (kCutOfM M + 1)` (super-exponential cutoff in `M`),
    `natDensity (fixedBarrierSurvSetC c M) N ≤ KConstE2 c * (M : ℝ) ^ (-cPrimeE2)`. -/
theorem odd_c_fixed_barrier_power_saving_superexp {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {M N : ℕ} (hM1 : 1 ≤ M) (hN1 : 1 ≤ N)
    (hN_cap : M0E2 c ≤ M → N < 2 ^ (kCutOfM M + 1)) :
    natDensity (fixedBarrierSurvSetC c M) N ≤ KConstE2 c * (M : ℝ) ^ (-cPrimeE2) := by
  by_cases hMge : M0E2 c ≤ M
  · have hlog_le : Nat.log 2 N ≤ kCutOfM M := by
      have hlt := hN_cap hMge; by_contra hgt
      have hpow := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mp (by omega : kCutOfM M + 1 ≤ Nat.log 2 N)
      omega
    have hbd := shell_bound_to_natDensity_bound (fixedBarrierSurvSetC c M)
      (B := 8 * (M : ℝ) ^ (-cPrimeE2)) (by positivity) hN1 hlog_le
      (fun _ hk => shell_density_bound_le_kCut hc hc3 hMge hk)
    calc natDensity (fixedBarrierSurvSetC c M) N
        ≤ 16 * (M : ℝ) ^ (-cPrimeE2) := by linarith
      _ ≤ KConstE2 c * (M : ℝ) ^ (-cPrimeE2) :=
          mul_le_mul_of_nonneg_right (KConstE2_ge_16 c) (by positivity)
  · exact small_barrier_natDensity_bound c M N hM1 (Nat.lt_of_not_ge hMge)

/-! ## 4. Theorem S2 (`PT #302` High-Minimum Decomposition) & Theorem S3 (Conditional Upgrade) -/

private lemma natCount_le_of_imp {A B : Set ℕ} {N : ℕ}
    (h : ∀ y : ℕ, 1 ≤ y → y ∈ A → y ∈ B) : natCount A N ≤ natCount B N := by
  unfold natCount
  have hb : ∀ S : Set ℕ, ∀ (inst : DecidablePred (· ∈ S)),
      ((Finset.Ico 1 (N + 1)).filter (· ∈ S)).card =
        ∑ y ∈ Finset.Ico 1 (N + 1), if y ∈ S then 1 else 0 := fun _ _ => by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hb A _, hb B _]
  refine Finset.sum_le_sum fun y hy => ?_
  by_cases hyA : y ∈ A
  · simp [hyA, h y (Finset.mem_Ico.mp hy).1 hyA]
  · simp [hyA]

/-- **Theorem S2 (`odd_c_fixed_barrier_high_min_pt302_decomp`, unconditional, zero `PT #298`):**
    for every `τ ∈ (0, 1)`, `PT #302` bounds the high-minimum component `B_c(M) ∩ E_τ` for all
    `N ≥ 2 ^ (2 * allTauShellThreshold c τ)`, cleanly isolating the remaining band component. -/
theorem odd_c_fixed_barrier_high_min_pt302_decomp {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (M : ℕ) (hM1 : 1 ≤ M) :
    let f : ℕ → ℝ := fun n => Real.exp ((Real.log (n : ℝ)) ^ τ)
    let Eτ := collatzExceptionalSetC c f
    let K₀ := allTauShellThreshold c τ
    (∀ N : ℕ, 2 ^ (2 * K₀) ≤ N →
      natDensity (fixedBarrierSurvSetC c M ∩ Eτ) N ≤
        3 * (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2))) ∧
    fixedBarrierSurvSetC c M ⊆
      (fixedBarrierSurvSetC c M ∩ Eτ) ∪
        {y : ℕ | 1 ≤ y ∧ M ≤ collatzOrbitMinC c y ∧ (collatzOrbitMinC c y : ℝ) ≤ f y} := by
  have _hM := hM1
  intro f Eτ K₀
  have hpt := unconditional_odd_c_subexp_all_tau_stretched_finite_N_rate hc hc3 hτ0 hτ1
  refine ⟨fun N hN => ?_, fun y hy => ?_⟩
  · have hmono : natDensity (fixedBarrierSurvSetC c M ∩ Eτ) N ≤ natDensity Eτ N :=
      div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (natCount_le_of_imp fun _ _ hy => hy.2)) (Nat.cast_nonneg _)
    exact hmono.trans (hpt.2.2.2.2.2 N hN)
  · by_cases hf : f y < (collatzOrbitMinC c y : ℝ)
    · exact Or.inl ⟨hy, hy.1, hf⟩
    · exact Or.inr ⟨hy.1, ((fixedBarrierSurvSetC_eq_exceptional_below c M).1 y hy.1).mp hy.2,
        le_of_not_gt hf⟩

/-- **Theorem S3 (`pushforward_non_inflation_implies_full_nashida_odd_c`, conditional):**
    combining Theorem S1 with `UniformPushforwardNonInflationC c (M0E2 c) ε` yields the full
    uniform-in-`N` odd-`c` Nashida contract `UniformFixedBarrierUpperBound` for all `M, N ≥ 1`. -/
theorem pushforward_non_inflation_implies_full_nashida_odd_c
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) {ε : ℕ → ℝ}
    (hpush : UniformPushforwardNonInflationC c (M0E2 c) ε) :
    UniformFixedBarrierUpperBound c (KConstE2 c * Real.exp (∑' m : ℕ, ε m)) cPrimeE2 := by
  rcases hpush with ⟨hε_nn, hε_sum, hstep⟩
  have hexp_ge1 : 1 ≤ Real.exp (∑' m : ℕ, ε m) := Real.one_le_exp (tsum_nonneg hε_nn)
  refine ⟨mul_pos (KConstE2_pos c) (Real.exp_pos _), cPrimeE2_pos, fun M hM1 N hMN => ?_⟩
  have hN1 : 1 ≤ N := le_trans hM1 hMN
  have hdens_eq : natDensity {y : ℕ | ¬ LandsBelowC c M y} N =
      natDensity (fixedBarrierSurvSetC c M) N := by
    unfold natDensity
    rw [le_antisymm
      (natCount_le_of_imp (A := {y : ℕ | ¬ LandsBelowC c M y}) (B := fixedBarrierSurvSetC c M)
        fun _ hy h => ⟨hy, h⟩)
      (natCount_le_of_imp (A := fixedBarrierSurvSetC c M) (B := {y : ℕ | ¬ LandsBelowC c M y})
        fun _ _ h => h.2)]
  rw [hdens_eq]
  by_cases hMge : M0E2 c ≤ M
  · set m₀ := Nat.log 2 (M - 1)
    set K_cut := kCutOfM M
    set B₀ : ℝ := 8 * (M : ℝ) ^ (-cPrimeE2)
    have hshell_ind : ∀ k : ℕ,
        dyadicShellDensity (fixedBarrierSurvSetC c M) k ≤
          B₀ * Real.exp (∑ i ∈ Finset.Icc (K_cut + 1) k, ε i) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        by_cases hk : k ≤ K_cut
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Real.exp_zero, mul_one]
          exact shell_density_bound_le_kCut hc hc3 hMge hk
        · obtain ⟨j_hi, hlo, hlt, hdk⟩ := hstep M hMge k (Nat.lt_of_not_ge hk)
          have hsup_le : (Finset.Icc m₀ j_hi).sup' (Finset.nonempty_Icc.mpr hlo)
              (fun j => dyadicShellDensity (fixedBarrierSurvSetC c M) j) ≤
              B₀ * Real.exp (∑ i ∈ Finset.Icc (K_cut + 1) (k - 1), ε i) :=
            Finset.sup'_le _ _ fun j hj => by
              have hj_le : j ≤ k - 1 := by have := (Finset.mem_Icc.mp hj).2; omega
              have hsum_le : ∑ i ∈ Finset.Icc (K_cut + 1) j, ε i ≤
                  ∑ i ∈ Finset.Icc (K_cut + 1) (k - 1), ε i :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hj_le)
                  (fun _ _ _ => hε_nn _)
              exact (ih j (by omega)).trans
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_le) (by positivity))
          have hsum_split : ∑ i ∈ Finset.Icc (K_cut + 1) k, ε i =
              ∑ i ∈ Finset.Icc (K_cut + 1) (k - 1), ε i + ε k := by
            have hsub : Finset.Icc (K_cut + 1) k = insert k (Finset.Icc (K_cut + 1) (k - 1)) := by
              ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsub, Finset.sum_insert (by simp; omega), add_comm]
          calc dyadicShellDensity (fixedBarrierSurvSetC c M) k
              ≤ (1 + ε k) * (B₀ * Real.exp (∑ i ∈ Finset.Icc (K_cut + 1) (k - 1), ε i)) :=
                hdk.trans (mul_le_mul_of_nonneg_left hsup_le (by linarith [hε_nn k]))
            _ ≤ Real.exp (ε k) * (B₀ * Real.exp (∑ i ∈ Finset.Icc (K_cut + 1) (k - 1), ε i)) :=
                mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (ε k)]) (by positivity)
            _ = B₀ * (Real.exp (∑ i ∈ Finset.Icc (K_cut + 1) (k - 1), ε i) * Real.exp (ε k)) := by ring
            _ = B₀ * Real.exp (∑ i ∈ Finset.Icc (K_cut + 1) k, ε i) := by
                rw [← Real.exp_add, ← hsum_split]
    have hbd := shell_bound_to_natDensity_bound (fixedBarrierSurvSetC c M)
      (by positivity) hN1 le_rfl (fun k _ => (hshell_ind k).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (hε_sum.sum_le_tsum _ fun _ _ => hε_nn _)) (by positivity)))
    have h16 : 2 * (B₀ * Real.exp (∑' m : ℕ, ε m)) =
        16 * Real.exp (∑' m : ℕ, ε m) * (M : ℝ) ^ (-cPrimeE2) := by dsimp only [B₀]; ring
    calc natDensity (fixedBarrierSurvSetC c M) N
        ≤ 16 * Real.exp (∑' m : ℕ, ε m) * (M : ℝ) ^ (-cPrimeE2) := h16 ▸ hbd
      _ ≤ KConstE2 c * Real.exp (∑' m : ℕ, ε m) * (M : ℝ) ^ (-cPrimeE2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (KConstE2_ge_16 c) (Real.exp_pos _).le) (by positivity)
  · calc natDensity (fixedBarrierSurvSetC c M) N
        ≤ KConstE2 c * (M : ℝ) ^ (-cPrimeE2) :=
          small_barrier_natDensity_bound c M N hM1 (Nat.lt_of_not_ge hMge)
      _ ≤ KConstE2 c * Real.exp (∑' m : ℕ, ε m) * (M : ℝ) ^ (-cPrimeE2) :=
          mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right (KConstE2_pos c).le hexp_ge1) (by positivity)

/-! ## 5. Exact `3x + 5` Cycles (`19, 23, 187, 347`), Absorption, & Foil Separation -/

private lemma syr_step5_eq {x y a : ℕ} (hx : 1 ≤ x) (hy_odd : y % 2 = 1)
    (heq : 2 ^ a * y = 3 * x + 5) : syrOddStepC 5 x = y := by
  have hmul : 2 ^ v2 (3 * x + 5) * syrOddStepC 5 x = 2 ^ a * y := by
    rw [two_pow_v2_mul_syrOddStepC hx, heq]
  have hsyr_odd : syrOddStepC 5 x % 2 = 1 := syrOddStepC_odd hx
  have hveq : v2 (3 * x + 5) = a := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨k, hk⟩ : 2 * 2 ^ v2 (3 * x + 5) ∣ 2 ^ a := by
        rw [← pow_succ']; exact Nat.pow_dvd_pow 2 (by omega)
      have h2 : 2 ∣ syrOddStepC 5 x := ⟨k * y, Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _)
        (by rw [hmul, hk]; ring)⟩
      omega
    · obtain ⟨k, hk⟩ : 2 * 2 ^ a ∣ 2 ^ v2 (3 * x + 5) := by
        rw [← pow_succ']; exact Nat.pow_dvd_pow 2 (by omega)
      have h2 : 2 ∣ y := ⟨k * syrOddStepC 5 x, Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _)
        (by rw [← hmul, hk]; ring)⟩
      omega
  rw [hveq] at hmul; exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) hmul

private lemma isOddSyrCycleC_of_orbit_list {m : ℕ} (hm_odd : m % 2 = 1) (hm_pos : 1 ≤ m)
    (L : List ℕ) (hL_pos : 0 < L.length) (h0 : L.getD 0 m = m)
    (hge : ∀ i < L.length, m ≤ L.getD i m)
    (hstep : ∀ i < L.length, syrOddStepC 5 (L.getD i m) = L.getD ((i + 1) % L.length) m) :
    IsOddSyrCycleC 5 m := by
  have hiter : ∀ k : ℕ, Nat.iterate (syrOddStepC 5) k m = L.getD (k % L.length) m := fun k => by
    induction k with
    | zero => rw [Function.iterate_zero_apply, Nat.zero_mod, h0]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hstep (k % L.length) (Nat.mod_lt k hL_pos)]
      congr 1; simp [Nat.add_mod]
  exact ⟨⟨hm_odd, hm_pos, fun j => by rw [hiter]; exact hge _ (Nat.mod_lt j hL_pos)⟩,
    L.length, hL_pos, by rw [hiter, Nat.mod_self, h0]⟩

private lemma cycle_5_187 : IsOddSyrCycleC 5 187 := by
  let L : List ℕ := [187, 283, 427, 643, 967, 1453, 1091, 1639, 2461,
    1847, 2773, 2081, 781, 587, 883, 1327, 1993]
  refine isOddSyrCycleC_of_orbit_list (by decide) (by decide) L (by decide) rfl (by decide) ?_
  intro i hi; have hi' : i < 17 := hi
  interval_cases i
  all_goals first
    | exact syr_step5_eq (a := 1) (by decide) (by decide) (by decide)
    | exact syr_step5_eq (a := 2) (by decide) (by decide) (by decide)
    | exact syr_step5_eq (a := 3) (by decide) (by decide) (by decide)
    | exact syr_step5_eq (a := 5) (by decide) (by decide) (by decide)

private lemma cycle_5_347 : IsOddSyrCycleC 5 347 := by
  let L : List ℕ := [347, 523, 787, 1183, 1777, 667, 1003, 1507, 2263,
    3397, 2549, 1913, 359, 541, 407, 613, 461]
  refine isOddSyrCycleC_of_orbit_list (by decide) (by decide) L (by decide) rfl (by decide) ?_
  intro i hi; have hi' : i < 17 := hi
  interval_cases i
  all_goals first
    | exact syr_step5_eq (a := 1) (by decide) (by decide) (by decide)
    | exact syr_step5_eq (a := 2) (by decide) (by decide) (by decide)
    | exact syr_step5_eq (a := 3) (by decide) (by decide) (by decide)
    | exact syr_step5_eq (a := 4) (by decide) (by decide) (by decide)

private lemma mem_surv_of_cycle {m M : ℕ} (hcyc : IsOddSyrCycleC 5 m) (hMm : M ≤ m) :
    m ∈ fixedBarrierSurvSetC 5 M :=
  ⟨hcyc.1.2.1, (stays_above_of_syr_min (by decide) hcyc.1.1 hcyc.1.2.1 ⟨⟨0, rfl⟩, hcyc.1.2.2⟩ hMm).2⟩

/-- **Non-Vacuity, Absorption, & Foil Witness (`three_x_plus_5_absorption_and_cycle_witness`):**
    exact `3x + 5` cycles `19, 23, 187, 347`, cycle-`19` absorption at `M = 20`, cycle-`23`
    absorption at `M = 24`, survival of `187, 347` at `M = 24`, `c = 3` exclusion, and
    `3x - 1` (`m = 5`) / `5x + 1` (`m = 13`) contrast. -/
theorem three_x_plus_5_absorption_and_cycle_witness :
    IsOddSyrCycleC 5 19 ∧ IsOddSyrCycleC 5 23 ∧
    IsOddSyrCycleC 5 187 ∧ IsOddSyrCycleC 5 347 ∧
    (19 ∈ fixedBarrierSurvSetC 5 19 ∧ 19 ∉ fixedBarrierSurvSetC 5 20) ∧
    (23 ∈ fixedBarrierSurvSetC 5 23 ∧ 23 ∉ fixedBarrierSurvSetC 5 24) ∧
    (187 ∈ fixedBarrierSurvSetC 5 24 ∧ 347 ∈ fixedBarrierSurvSetC 5 24) ∧
    (3 % 3 = 0) ∧
    ((fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n - 1) / 2)^[3] 5 = 5) ∧
    ((fun n : ℕ => if n % 2 = 0 then n / 2 else (5 * n + 1) / 2)^[7] 13 = 13) := by
  have h19 := three_x_plus_5_c1_sharpness_and_nonvacuity_witness.2.1
  have h23 := three_x_plus_5_c1_sharpness_and_nonvacuity_witness.2.2.1
  have h187 := cycle_5_187
  have h347 := cycle_5_347
  exact ⟨h19, h23, h187, h347,
    ⟨mem_surv_of_cycle h19 le_rfl, (fixedBarrierSurvSetC_eq_exceptional_below 5 20).2.2 19 (by decide) (by decide)⟩,
    ⟨mem_surv_of_cycle h23 le_rfl, (fixedBarrierSurvSetC_eq_exceptional_below 5 24).2.2 23 (by decide) (by decide)⟩,
    ⟨mem_surv_of_cycle h187 (by decide), mem_surv_of_cycle h347 (by decide)⟩,
    by decide, by decide, by decide⟩

/-! ## 6. Principal Bundled Declaration (`PT #324`, Zero `PT #298`) -/

/-- **Principal Declaration `#324` (`odd_c_fixed_barrier_power_saving_core`):**
    un-scooped odd-`c` (`3 ∤ c`) generalisation of Nashida's fixed-barrier power-saving bound
    (`doi:10.5281/zenodo.22986670`), crediting El Jaouhari (`doi:10.5281/zenodo.24143728`) and
    Siegel-O'Dwyer (`arXiv:2609.33018`), with `collatz_conjecture_closed = false` and
    `wall3_q1_closed_ours = false`. -/
theorem odd_c_fixed_barrier_power_saving_core :
    (∀ {c M : ℕ}, M0E2 c ≤ M → M < 2 ^ kCutOfM M) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 → ∀ {M N : ℕ}, 1 ≤ M → 1 ≤ N →
      (M0E2 c ≤ M → N < 2 ^ (kCutOfM M + 1)) →
      natDensity (fixedBarrierSurvSetC c M) N ≤ KConstE2 c * (M : ℝ) ^ (-cPrimeE2)) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 → ∀ {τ : ℝ}, 0 < τ → τ < 1 →
      ∀ M : ℕ, 1 ≤ M → ∀ N : ℕ, 2 ^ (2 * allTauShellThreshold c τ) ≤ N →
      natDensity (fixedBarrierSurvSetC c M ∩
        collatzExceptionalSetC c (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))) N ≤
        3 * (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2))) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 → ∀ {ε : ℕ → ℝ},
      UniformPushforwardNonInflationC c (M0E2 c) ε →
      UniformFixedBarrierUpperBound c (KConstE2 c * Real.exp (∑' m : ℕ, ε m)) cPrimeE2) ∧
    (IsOddSyrCycleC 5 19 ∧ IsOddSyrCycleC 5 23 ∧
      IsOddSyrCycleC 5 187 ∧ IsOddSyrCycleC 5 347 ∧
      19 ∉ fixedBarrierSurvSetC 5 20 ∧ 23 ∉ fixedBarrierSurvSetC 5 24) ∧
    (∃ collatz_conjecture_closed wall3_q1_closed_ours : Bool,
      collatz_conjecture_closed = false ∧ wall3_q1_closed_ours = false) :=
  ⟨fun hM => m_lt_two_pow_kCutOfM hM,
   fun hc hc3 _ _ hM1 hN1 hcap => odd_c_fixed_barrier_power_saving_superexp hc hc3 hM1 hN1 hcap,
   fun hc hc3 _ hτ0 hτ1 M hM1 N hN =>
     (odd_c_fixed_barrier_high_min_pt302_decomp hc hc3 hτ0 hτ1 M hM1).1 N hN,
   fun hc hc3 _ hpush => pushforward_non_inflation_implies_full_nashida_odd_c hc hc3 hpush,
   let hw := three_x_plus_5_absorption_and_cycle_witness
   ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1.2, hw.2.2.2.2.2.1.2⟩,
   ⟨false, false, rfl, rfl⟩⟩

end PostTaoBridge.OddCFixedBarrierPowerSavingCore

/- APAF Bioinformatics | OddCFixedBarrierPowerSavingCore.lean | Approved | 2026-12-29 -/
