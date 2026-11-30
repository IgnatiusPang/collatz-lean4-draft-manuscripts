/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.TwoLogMeasureSharp
import CollatzAnalytic.EffectiveMultiTermSUnit
import CollatzAnalytic.QuasiBalancedRhinGap
import CollatzAnalytic.InhomogeneousCycleElimination
import CollatzAnalytic.UnconditionalCycles

/-!
# Phase 72 Track 3: tight-constant companions (`K = 15 * 10 ^ 55`, `κ = 14`)

Phase 69A proved the `κ = 14` two-logarithm measure with the constant `15 * 10 ^ 55` in place of
`11801 ^ 22890` (`linear_form_kappa14_tight_small`). This module propagates that constant to the
consumers that still state `11801 ^ 22890`. Every existing statement is left untouched.

**Scope.** These are constant improvements of existing statements, not new exclusion mechanisms.
No previously open case of the cycle problem is closed here.

1. **Floor-free integer form** (`three_pow_le_gap_mul_tight`): for all `A S` with `3 ^ A < 2 ^ S`,
   `3 ^ A ≤ (2 ^ S - 3 ^ A) * (15 * 10 ^ 55 * S ^ 14)`. `ScaledRhinForm23` carries the floor
   `11801 ≤ A`; with the old constant that floor was harmless, because `K * S ^ 14 < 3 ^ A` first
   holds at `A = 195513`. With the tight constant it first holds at `A = 191`, so the floor would
   be the binding hypothesis. The real linear form has no floor, hence neither do the companions.
2. **`EffectiveMultiTermSUnit` companions:** split-scale (`effective_tight_split_scale_runs_no_cycle`,
   `effective_tight_split_scale_no_cycle`), `ScalePeel` cascade (`effective_tight_cascade_no_cycle`),
   bi-radix peel (`effective_tight_biradix_peel_no_cycle`) and Perron root repulsion
   (`perron_cycle_root_tight_repulsion`), all without `11801 ≤ A`.
3. **`InhomogeneousCycleElimination` Mode C companion** (`integer_cycle_tight_floor_contradiction`).
4. **`QuasiBalancedRhinGap` companion:** `tightKSwapCutoff k D₀ = 20 * k * (k + D₀ + 31)` with no
   `23603` floor; it is below both existing cutoffs for every `k`, `D₀`
   (`tightKSwapCutoff_le_unconditional`, `tightKSwapCutoff_le_unconditional20`).
5. **`UnconditionalCycles` companion:** the quasi-balanced `k`-swap exponential bound with
   `15 * 10 ^ 55 * S ^ 14 + 1` in place of `11801 ^ 28 * S ^ 85 + 1`.

Non-vacuity: the residual hypotheses of items 2 are met by the explicit family `tailOnes B`
(`B` even steps followed by `t` odd steps), for example at `(B, t) = (234, 400)`, where
`A = 400` is below both the old floor `11801` and the old onset `195513`. That family is a
one-circuit word, so the exclusion it yields is not new (Steiner); it only shows the hypotheses hold.

Audit lab: `simulations/discovery/tight_constant_audit_lab.py`.
-/

namespace CollatzAnalytic.TightConstantCompanions

open scoped BigOperators
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.NoTwoSwapCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CyclicShiftHornerResultant
open CollatzAnalytic.QuasiBalancedKSwap
open CollatzAnalytic.CircularKSwapPigeonhole
open CollatzAnalytic.MultiTermSUnitCluster
open CollatzAnalytic.EffectiveMultiTermSUnit
open CollatzAnalytic.InhomogeneousCycleElimination
open CollatzAnalytic.QuasiBalancedRhinGap

/-! ### 1. Floor-free integer form of the tight `κ = 14` measure -/

private lemma exponent_lt_of_pow_lt {A S : ℕ} (h : 3 ^ A < 2 ^ S) : A < S := by
  by_contra hle
  have hSA : S ≤ A := by omega
  have h23 : 2 ^ A ≤ 3 ^ A := Nat.pow_le_pow_left (by decide) A
  have h2s : 2 ^ S ≤ 2 ^ A := Nat.pow_le_pow_right (by decide) hSA
  omega

/-- Real form: `3 ^ A ≤ (2 ^ S - 3 ^ A) * (15 * 10 ^ 55 * S ^ 14)` for all `3 ^ A < 2 ^ S`. -/
theorem three_pow_le_gap_mul_tight_real (A S : ℕ) (hlt : 3 ^ A < 2 ^ S) :
    (3 : ℝ) ^ A ≤ ((2 : ℝ) ^ S - (3 : ℝ) ^ A) * ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) := by
  have hAS : A < S := exponent_lt_of_pow_lt hlt
  have hS1 : 1 ≤ S := by omega
  have hΛ := linear_form_pos_of_pow_lt hlt
  have hlin := CollatzAnalytic.linear_form_kappa14_tight_small S A hS1 hAS.le
  rw [abs_of_pos hΛ] at hlin
  have hexp : Real.exp ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) =
      (2 : ℝ) ^ S / (3 : ℝ) ^ A := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
      Real.exp_log (by norm_num)]
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ A := by positivity
  have hΛle : ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) * (3 : ℝ) ^ A ≤
      (2 : ℝ) ^ S - (3 : ℝ) ^ A := by
    have h1 := Real.add_one_le_exp ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3)
    rw [hexp] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 h3pos.le
    rw [div_mul_cancel₀ _ h3pos.ne'] at h2
    linarith
  have hKS : (0 : ℝ) ≤ (15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14 := by positivity
  calc (3 : ℝ) ^ A = 1 * (3 : ℝ) ^ A := (one_mul _).symm
    _ ≤ (((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) *
          ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14)) * (3 : ℝ) ^ A :=
        mul_le_mul_of_nonneg_right hlin h3pos.le
    _ = (((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) * (3 : ℝ) ^ A) *
          ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) := by ring
    _ ≤ ((2 : ℝ) ^ S - (3 : ℝ) ^ A) * ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) :=
        mul_le_mul_of_nonneg_right hΛle hKS

/-- **Floor-free tight `κ = 14` form:** for all `A S` with `3 ^ A < 2 ^ S`,
`3 ^ A ≤ (2 ^ S - 3 ^ A) * (15 * 10 ^ 55 * S ^ 14)`. This is the body of
`ScaledRhinForm23 (15 * 10 ^ 55) 14` without the hypothesis `11801 ≤ A`. -/
theorem three_pow_le_gap_mul_tight (A S : ℕ) (hlt : 3 ^ A < 2 ^ S) :
    3 ^ A ≤ (2 ^ S - 3 ^ A) * (15 * 10 ^ 55 * S ^ 14) := by
  have hreal := three_pow_le_gap_mul_tight_real A S hlt
  have hcast : ((3 ^ A : ℕ) : ℝ) ≤ (((2 ^ S - 3 ^ A) * (15 * 10 ^ 55 * S ^ 14) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hlt.le]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact hreal
  exact_mod_cast hcast

/-- Integer-cast version used by the residual-scale companions. -/
theorem three_pow_le_gap_mul_tight_int (A S : ℕ) (hlt : 3 ^ A < 2 ^ S) :
    (3 : ℤ) ^ A ≤ ((2 : ℤ) ^ S - (3 : ℤ) ^ A) * ((15 * 10 ^ 55 : ℤ) * (S : ℤ) ^ 14) := by
  have hnat := three_pow_le_gap_mul_tight A S hlt
  have hz : ((3 ^ A : ℕ) : ℤ) ≤ (((2 ^ S - 3 ^ A) * (15 * 10 ^ 55 * S ^ 14) : ℕ) : ℤ) :=
    Nat.cast_le.mpr hnat
  rw [Nat.cast_mul, Nat.cast_sub hlt.le] at hz
  push_cast at hz
  exact hz

/-- A residual with `|R| * (15 * 10 ^ 55 * S ^ 14) < 3 ^ A` is strictly below `2 ^ S - 3 ^ A`. -/
theorem abs_lt_gap_of_tight_scale {A S : ℕ} (hS : 1 ≤ S) (hlt : 3 ^ A < 2 ^ S) {R : ℤ}
    (hR : |R| * ((15 * 10 ^ 55 : ℤ) * (S : ℤ) ^ 14) < (3 : ℤ) ^ A) :
    |R| < (2 : ℤ) ^ S - (3 : ℤ) ^ A := by
  have hS_posZ : (0 : ℤ) < (S : ℤ) := by exact_mod_cast hS
  have hK_pos : (0 : ℤ) < (15 * 10 ^ 55 : ℤ) * (S : ℤ) ^ 14 :=
    mul_pos (by norm_num) (pow_pos hS_posZ 14)
  exact lt_of_mul_lt_mul_right (lt_of_lt_of_le hR (three_pow_le_gap_mul_tight_int A S hlt))
    hK_pos.le

/-- Non-vacuity at the `2 ^ 27` scale: `(A, S) = (17, 27)`, `2 ^ 27 = 134217728`. -/
example : 134217728 = 2 ^ 27 ∧
    3 ^ 17 ≤ (2 ^ 27 - 3 ^ 17) * (15 * 10 ^ 55 * 27 ^ 14) :=
  ⟨rfl, three_pow_le_gap_mul_tight 17 27 (by decide)⟩

set_option exponentiation.threshold 1000 in
/-- Non-vacuity below the old floor, with a nontrivial residual range: at `(A, S) = (400, 634)`
the hypothesis `3 ^ A < 2 ^ S` holds and the admissible residual bound exceeds `2 ^ 234`. -/
example : 3 ^ 400 < 2 ^ 634 ∧ 2 ^ 234 * (15 * 10 ^ 55 * 634 ^ 14) < 3 ^ 400 ∧
    3 ^ 400 ≤ (2 ^ 634 - 3 ^ 400) * (15 * 10 ^ 55 * 634 ^ 14) :=
  ⟨by norm_num, by norm_num, three_pow_le_gap_mul_tight 400 634 (by norm_num)⟩

/-! ### 2. `EffectiveMultiTermSUnit` companions -/

/-- **Tight split-scale exclusion, run-sum form:** companion of
`effective_rhin_kappa14_split_scale_no_cycle` with `15 * 10 ^ 55` and no `11801 ≤ A`. -/
theorem effective_tight_split_scale_runs_no_cycle {S : ℕ} (hS : 1 ≤ S) (w : ℕ → Bool)
    (hratio : 3 ^ onesTotal S w < 2 ^ S)
    (front : List SUnitRunCluster) (a_last : ℕ) (ha_S : a_last ≤ S)
    (hsum : wordC S w = runClusterSUnitSum (front ++ [(S - a_last, a_last)]))
    (hA_eq : onesAfterRuns (front ++ [(S - a_last, a_last)]) = onesTotal S w)
    (hΔ_ne : (runClusterSUnitSum front : ℤ) + (2 : ℤ) ^ (S - a_last) -
        (3 : ℤ) ^ (onesTotal S w - a_last) ≠ 0)
    (hΔ_scale :
      |(runClusterSUnitSum front : ℤ) + (2 : ℤ) ^ (S - a_last) -
          (3 : ℤ) ^ (onesTotal S w - a_last)| *
        ((15 * 10 ^ 55 : ℤ) * (S : ℤ) ^ 14) < (3 : ℤ) ^ onesTotal S w) :
    ¬ (((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ∣ (wordC S w : ℤ)) ∧
    ∀ (x : ℕ → ℕ), (∀ k, 1 ≤ x k) → (∀ k, x (k + S) = x k) →
      (∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) → False :=
  effective_split_scale_runs_no_cycle hS w hratio front a_last ha_S hsum hA_eq hΔ_ne
    (abs_lt_gap_of_tight_scale hS hratio hΔ_scale)

/-- **Tight split-scale exclusion, `extractOneRuns` form.** -/
theorem effective_tight_split_scale_no_cycle {S : ℕ} (hS : 1 ≤ S) (w : ℕ → Bool)
    (hratio : 3 ^ onesTotal S w < 2 ^ S)
    (front : List SUnitRunCluster) (a_last : ℕ) (ha_S : a_last ≤ S)
    (hruns : extractOneRuns S w = front ++ [(S - a_last, a_last)])
    (hΔ_ne : (runClusterSUnitSum front : ℤ) + (2 : ℤ) ^ (S - a_last) -
        (3 : ℤ) ^ (onesTotal S w - a_last) ≠ 0)
    (hΔ_scale :
      |(runClusterSUnitSum front : ℤ) + (2 : ℤ) ^ (S - a_last) -
          (3 : ℤ) ^ (onesTotal S w - a_last)| *
        ((15 * 10 ^ 55 : ℤ) * (S : ℤ) ^ 14) < (3 : ℤ) ^ onesTotal S w) :
    ¬ (((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ∣ (wordC S w : ℤ)) ∧
    ∀ (x : ℕ → ℕ), (∀ k, 1 ≤ x k) → (∀ k, x (k + S) = x k) →
      (∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) → False :=
  effective_split_scale_multicluster_no_cycle hS w hratio front a_last ha_S hruns hΔ_ne
    (abs_lt_gap_of_tight_scale hS hratio hΔ_scale)

/-- **Tight `ScalePeel` cascade exclusion:** companion of
`effective_rhin_kappa14_cascade_no_cycle` with `15 * 10 ^ 55` and no `11801 ≤ A`. -/
theorem effective_tight_cascade_no_cycle {S : ℕ} (hS : 1 ≤ S) (w : ℕ → Bool)
    (hratio : 3 ^ onesTotal S w < 2 ^ S) (R : ℤ)
    (hcasc : ScalePeel ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) (wordC S w : ℤ) R)
    (hR_ne : R ≠ 0)
    (hR_scale : |R| * ((15 * 10 ^ 55 : ℤ) * (S : ℤ) ^ 14) < (3 : ℤ) ^ onesTotal S w) :
    ¬ (((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ∣ (wordC S w : ℤ)) ∧
    ∀ (x : ℕ → ℕ), (∀ k, 1 ≤ x k) → (∀ k, x (k + S) = x k) →
      (∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) → False :=
  split_scale_cascade_no_cycle hS w hratio R hcasc hR_ne
    (abs_lt_gap_of_tight_scale hS hratio hR_scale)

/-- **Tight bi-radix peel exclusion:** companion of
`effective_rhin_kappa14_biradix_peel_no_cycle` with `15 * 10 ^ 55` and no `11801 ≤ A`. -/
theorem effective_tight_biradix_peel_no_cycle {S : ℕ} (hS : 1 ≤ S) (w : ℕ → Bool)
    (hratio : 3 ^ onesTotal S w < 2 ^ S) (g a : ℕ) (c R : ℤ)
    (hpeel : (wordC S w : ℤ) + c * ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) =
      (2 : ℤ) ^ g * (3 : ℤ) ^ a * R)
    (hR_ne : R ≠ 0)
    (hR_scale : |R| * ((15 * 10 ^ 55 : ℤ) * (S : ℤ) ^ 14) < (3 : ℤ) ^ onesTotal S w) :
    ∀ (x : ℕ → ℕ), (∀ k, 1 ≤ x k) → (∀ k, x (k + S) = x k) →
      (∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) → False := by
  have hA1 : 1 ≤ onesTotal S w := by
    by_contra h0
    have hz : onesTotal S w = 0 := by omega
    rw [hz, pow_zero] at hR_scale
    have h1 : 1 ≤ |R| := Int.one_le_abs hR_ne
    have hS1 : (1 : ℤ) ≤ (S : ℤ) := by exact_mod_cast hS
    have hS14 : (1 : ℤ) ≤ (S : ℤ) ^ 14 := one_le_pow₀ hS1
    nlinarith
  have hD2 : ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) % 2 ≠ 0 := by
    have h2 : (2 : ℤ) ∣ (2 : ℤ) ^ S := dvd_pow_self 2 (by omega)
    have h3 : ((3 : ℤ) ^ onesTotal S w) % 2 = 1 := by
      have : Odd ((3 : ℤ) ^ onesTotal S w) := Odd.pow (by decide)
      exact Int.odd_iff.mp this
    omega
  have hD3 : ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) % 3 ≠ 0 := by
    have h3 : (3 : ℤ) ∣ (3 : ℤ) ^ onesTotal S w := dvd_pow_self 3 (by omega)
    have h2 : ¬ (3 : ℤ) ∣ (2 : ℤ) ^ S := by
      intro hdvd
      have := Int.Prime.dvd_pow' (by norm_num : Nat.Prime 3) hdvd
      omega
    omega
  exact (effective_tight_cascade_no_cycle hS w hratio R
    (ScalePeel.peel23 g a c _ R hpeel hD2 hD3) hR_ne hR_scale).2

/-- **Tight Perron root repulsion:** companion of `perron_cycle_root_rhin_kappa14_repulsion`
with `15 * 10 ^ 55` and `1 ≤ A` in place of `11801 ≤ A`. -/
theorem perron_cycle_root_tight_repulsion (A S : ℕ) (hA : 1 ≤ A) (hratio : 3 ^ A < 2 ^ S)
    {ρ : ℝ} (hρ_lo : 1 < ρ) (hρ_hi : ρ < 2) (hroot : (ρ + 1) ^ A = ρ ^ S) :
    (3 : ℝ) ^ A / ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 15 * (2 : ℝ) ^ (S - 1)) < 2 - ρ := by
  have hAS : A < S := exponent_lt_of_pow_lt hratio
  have hS2 : 2 ≤ S := by omega
  have hsnd := (perron_cycle_root_two_sided_sandwich A S hA hS2 hratio hρ_lo hρ_hi hroot).1
  have hrhinR := three_pow_le_gap_mul_tight_real A S hratio
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have hden_pos : (0 : ℝ) < (15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14 :=
    mul_pos (by norm_num) (pow_pos hS_pos 14)
  have hD_lb : (3 : ℝ) ^ A / ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) ≤ (2 : ℝ) ^ S - (3 : ℝ) ^ A :=
    (div_le_iff₀ hden_pos).mpr hrhinR
  have hS2_pos : (0 : ℝ) < (S : ℝ) * (2 : ℝ) ^ (S - 1) :=
    mul_pos hS_pos (pow_pos (by norm_num : (0 : ℝ) < 2) (S - 1))
  have hdiv := div_le_div_of_nonneg_right hD_lb hS2_pos.le
  have heq : ((3 : ℝ) ^ A / ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14)) / ((S : ℝ) * (2 : ℝ) ^ (S - 1)) =
      (3 : ℝ) ^ A / ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 15 * (2 : ℝ) ^ (S - 1)) := by
    rw [div_div]
    congr 1
    ring
  rw [heq] at hdiv
  exact lt_of_le_of_lt hdiv hsnd

/-- Non-vacuity of `perron_cycle_root_tight_repulsion` at `(A, S) = (17, 27)` (`2 ^ 27 = 134217728`):
a Perron root exists and is repelled from `2`. `A = 17` is far below the old floor `11801`. -/
example : 134217728 = 2 ^ 27 ∧ ∃ ρ ∈ Set.Ioo (1 : ℝ) 2, (ρ + 1) ^ 17 = ρ ^ 27 ∧
    (3 : ℝ) ^ 17 / ((15 * 10 ^ 55 : ℝ) * ((27 : ℕ) : ℝ) ^ 15 * (2 : ℝ) ^ (27 - 1)) < 2 - ρ := by
  refine ⟨rfl, ?_⟩
  obtain ⟨ρ, hρ, hroot⟩ :=
    exists_perron_cycle_root_Ioo_one_two 17 27 (by decide) (by decide) (by decide)
  exact ⟨ρ, hρ, hroot,
    perron_cycle_root_tight_repulsion 17 27 (by decide) (by decide) hρ.1 hρ.2 hroot⟩

/-! ### 3. Non-vacuity family `tailOnes B`: `B` even steps, then odd steps -/

/-- The word `0 ^ B 1 ^ ∞`, read on a window of length `B + t` as `0 ^ B 1 ^ t`. -/
def tailOnes (B : ℕ) : ℕ → Bool := fun k => decide (B ≤ k)

private lemma tailOnes_prefix (B n : ℕ) (hn : n ≤ B) :
    onesTotal n (tailOnes B) = 0 ∧ wordC n (tailOnes B) = 0 := by
  induction n with
  | zero => simp [onesTotal, wordC]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hf : tailOnes B n = false := by simp [tailOnes]; omega
    rw [onesTotal_succ, wordC_succ, hf]
    simp [h1, h2]

/-- Closed forms on the window `B + t`: `onesTotal = t` and `wordC + 2 ^ (B + t) = 2 ^ B * 3 ^ t`. -/
theorem tailOnes_onesTotal_wordC (B t : ℕ) :
    onesTotal (B + t) (tailOnes B) = t ∧
      wordC (B + t) (tailOnes B) + 2 ^ (B + t) = 2 ^ B * 3 ^ t := by
  induction t with
  | zero =>
    obtain ⟨h1, h2⟩ := tailOnes_prefix B B le_rfl
    simp [h1, h2]
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    have ht : tailOnes B (B + t) = true := by simp [tailOnes]
    rw [← Nat.add_assoc, onesTotal_succ, wordC_succ, ht]
    simp only [↓reduceIte]
    have e1 : 2 ^ (B + t + 1) = 2 * 2 ^ (B + t) := by ring
    have e2 : 2 ^ B * 3 ^ (t + 1) = 3 * (2 ^ B * 3 ^ t) := by ring
    refine ⟨by omega, ?_⟩
    rw [e1, e2]
    omega

/-- Run-sum form of `wordC` on `0 ^ B 1 ^ t`: a single cluster `(B, t)`. -/
theorem tailOnes_wordC_eq_runSum (B t : ℕ) :
    wordC (B + t) (tailOnes B) =
      runClusterSUnitSum (([] : List SUnitRunCluster) ++ [(B + t - t, t)]) := by
  obtain ⟨_, hC⟩ := tailOnes_onesTotal_wordC B t
  have hle : (2 : ℕ) ^ t ≤ 3 ^ t := Nat.pow_le_pow_left (by decide) t
  have e : 2 ^ B * (3 ^ t - 2 ^ t) + 2 ^ (B + t) = 2 ^ B * 3 ^ t := by
    rw [Nat.mul_sub, pow_add]
    exact Nat.sub_add_cancel (Nat.mul_le_mul_left _ hle)
  simp only [List.nil_append, runClusterSUnitSum, onesAfterRuns, pow_zero, one_mul,
    Nat.add_sub_cancel, Nat.add_zero]
  omega

/-- **Tight bi-radix exclusion on `0 ^ B 1 ^ t`:** the peel
`wordC + (2 ^ S - 3 ^ t) = 3 ^ t * (2 ^ B - 1)` has residual `2 ^ B - 1`, so the word carries no
positive cycle once `(2 ^ B - 1) * (15 * 10 ^ 55 * (B + t) ^ 14) < 3 ^ t`. One-circuit words are
already excluded elsewhere in the library; this is a non-vacuity family, not a new exclusion. -/
theorem tailOnes_no_cycle_tight (B t : ℕ) (hB : 1 ≤ B) (hratio : 3 ^ t < 2 ^ (B + t))
    (hscale : ((2 : ℤ) ^ B - 1) * ((15 * 10 ^ 55 : ℤ) * ((B + t : ℕ) : ℤ) ^ 14) < (3 : ℤ) ^ t) :
    ∀ (x : ℕ → ℕ), (∀ k, 1 ≤ x k) → (∀ k, x (k + (B + t)) = x k) →
      (∀ k, IsCollatzStep (tailOnes B k) (x k) (x (k + 1))) → False := by
  obtain ⟨hA, hC⟩ := tailOnes_onesTotal_wordC B t
  have h2B : (2 : ℤ) ≤ (2 : ℤ) ^ B := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ B := pow_le_pow_right₀ (by norm_num) hB
  have hCz : (wordC (B + t) (tailOnes B) : ℤ) + (2 : ℤ) ^ (B + t) = (2 : ℤ) ^ B * (3 : ℤ) ^ t := by
    exact_mod_cast hC
  refine effective_tight_biradix_peel_no_cycle (S := B + t) (by omega) (tailOnes B)
    (by rw [hA]; exact hratio) 0 t 1 ((2 : ℤ) ^ B - 1) ?_ (by omega) ?_
  · rw [hA]
    linear_combination hCz
  · rw [hA, abs_of_nonneg (by linarith)]
    exact hscale

set_option exponentiation.threshold 1000 in
/-- **Non-vacuity of the tight residual hypotheses** at `(B, t) = (234, 400)`: `S = 634`,
`A = 400 < 11801`, residual `2 ^ 234 - 1`. The old constant admits no residual at all here. -/
example : ∀ (x : ℕ → ℕ), (∀ k, 1 ≤ x k) → (∀ k, x (k + (234 + 400)) = x k) →
    (∀ k, IsCollatzStep (tailOnes 234 k) (x k) (x (k + 1))) → False :=
  tailOnes_no_cycle_tight 234 400 (by decide) (by norm_num) (by norm_num)

set_option exponentiation.threshold 1000 in
/-- Non-vacuity of the run-sum split-scale hypotheses on the same word (`front = []`,
`a_last = t`, `Δ = 2 ^ B - 1`): divisibility fails for `(B, t) = (234, 400)`. -/
example : ¬ (((2 : ℤ) ^ (234 + 400) - (3 : ℤ) ^ onesTotal (234 + 400) (tailOnes 234)) ∣
    (wordC (234 + 400) (tailOnes 234) : ℤ)) := by
  obtain ⟨hA, _⟩ := tailOnes_onesTotal_wordC 234 400
  have hsum := tailOnes_wordC_eq_runSum 234 400
  refine (effective_tight_split_scale_runs_no_cycle (S := 234 + 400) (by decide) (tailOnes 234)
    (by rw [hA]; norm_num) [] 400 (by decide) hsum (by rw [hA]; simp [onesAfterRuns]) ?_ ?_).1
  · rw [hA]; norm_num [runClusterSUnitSum]
  · rw [hA]; norm_num [runClusterSUnitSum]

/-! ### 4. `InhomogeneousCycleElimination` Mode C companion -/

private lemma trajectory_rotate_wordC_eq' {S : ℕ} (w : ℕ → Bool) (h_per : ∀ k, w (k + S) = w k)
    (x : ℕ → ℕ) (hx_per : ∀ k, x (k + S) = x k)
    (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) (m : ℕ) :
    (wordC S (rotateWord m w) : ℤ) =
      ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) * (x m : ℤ) := by
  have hblk := collatz_block_eq_wordC S (rotateWord m w) (fun k => x (k + m))
    (fun k _ => by simpa [rotateWord, Nat.add_assoc, Nat.add_comm 1 m] using h_step (k + m))
  simp only [Nat.zero_add] at hblk
  have hxm : x (S + m) = x m := by rw [Nat.add_comm, hx_per]
  rw [hxm, onesTotal_rotate m S w h_per] at hblk
  have hz : ((2 ^ S * x m : ℕ) : ℤ) =
      ((3 ^ onesTotal S w * x m + wordC S (rotateWord m w) : ℕ) : ℤ) :=
    congrArg Nat.cast hblk
  push_cast at hz
  linarith

/-- **Tight Mode C floor contradiction:** companion of
`integer_cycle_rhin_kappa14_floor_contradiction` with `15 * 10 ^ 55` and no `11801 ≤ A`. -/
theorem integer_cycle_tight_floor_contradiction {S : ℕ} (w : ℕ → Bool)
    (h_per : ∀ k, w (k + S) = w k) (x : ℕ → ℕ)
    (hx_per : ∀ k, x (k + S) = x k) (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (hratio : 3 ^ onesTotal S w < 2 ^ S)
    (m x_floor : ℕ) (hxm : x_floor ≤ x m)
    (hlt : wordC S (rotateWord m w) * (15 * 10 ^ 55 * S ^ 14) <
      3 ^ onesTotal S w * x_floor) :
    False := by
  have hrhin := three_pow_le_gap_mul_tight (onesTotal S w) S hratio
  have hxC := trajectory_rotate_wordC_eq' w h_per x hx_per h_step m
  have hD_nat : (2 ^ S - 3 ^ onesTotal S w) * x m = wordC S (rotateWord m w) := by
    have hle : 3 ^ onesTotal S w ≤ 2 ^ S := le_of_lt hratio
    zify [hle]
    linarith
  have hxm_mul : (2 ^ S - 3 ^ onesTotal S w) * x_floor ≤ wordC S (rotateWord m w) := by
    calc
      (2 ^ S - 3 ^ onesTotal S w) * x_floor ≤ (2 ^ S - 3 ^ onesTotal S w) * x m :=
        Nat.mul_le_mul_left _ hxm
      _ = wordC S (rotateWord m w) := hD_nat
  have hmul : 3 ^ onesTotal S w * x_floor ≤
      (2 ^ S - 3 ^ onesTotal S w) * (15 * 10 ^ 55 * S ^ 14) * x_floor :=
    Nat.mul_le_mul_right x_floor hrhin
  have hre : (2 ^ S - 3 ^ onesTotal S w) * (15 * 10 ^ 55 * S ^ 14) * x_floor =
      ((2 ^ S - 3 ^ onesTotal S w) * x_floor) * (15 * 10 ^ 55 * S ^ 14) := by ring
  rw [hre] at hmul
  have hup := Nat.mul_le_mul_right (15 * 10 ^ 55 * S ^ 14) hxm_mul
  omega

set_option exponentiation.threshold 1000 in
/-- Non-vacuity of the arithmetic hypotheses of `integer_cycle_tight_floor_contradiction`
(the conclusion is `False`, so the trajectory hypotheses cannot be witnessed): on `0 ^ 234 1 ^ 400`
at `m = 0`, any floor `x_floor ≥ 2 ^ 234 * (15 * 10 ^ 55 * 634 ^ 14)`, which is above `2 ^ 27`,
meets `hratio` and `hlt`. -/
example : ∃ x_floor : ℕ, 2 ^ 27 < x_floor ∧
    3 ^ onesTotal (234 + 400) (tailOnes 234) < 2 ^ (234 + 400) ∧
    wordC (234 + 400) (rotateWord 0 (tailOnes 234)) * (15 * 10 ^ 55 * (234 + 400) ^ 14) <
      3 ^ onesTotal (234 + 400) (tailOnes 234) * x_floor := by
  obtain ⟨hA, hC⟩ := tailOnes_onesTotal_wordC 234 400
  refine ⟨2 ^ 234 * (15 * 10 ^ 55 * (234 + 400) ^ 14), by norm_num, by rw [hA]; norm_num, ?_⟩
  rw [hA, rotateWord_zero]
  have hlt : wordC (234 + 400) (tailOnes 234) < 2 ^ 234 * 3 ^ 400 := by
    have : 0 < 2 ^ (234 + 400) := Nat.pow_pos (by decide)
    omega
  calc wordC (234 + 400) (tailOnes 234) * (15 * 10 ^ 55 * (234 + 400) ^ 14)
      < 2 ^ 234 * 3 ^ 400 * (15 * 10 ^ 55 * (234 + 400) ^ 14) :=
        Nat.mul_lt_mul_of_pos_right hlt (by norm_num)
    _ = 3 ^ 400 * (2 ^ 234 * (15 * 10 ^ 55 * (234 + 400) ^ 14)) := by ring

/-! ### 5. `QuasiBalancedRhinGap` companion: `tightKSwapCutoff` -/

/-- Closed-form cutoff for the tight `κ = 14` constant: `20 * k * (k + D₀ + 31)`. Compare
`unconditionalKSwapCutoff20 k D₀ = max 23603 (20 * k * (k + D₀ + 53412))` and
`unconditionalKSwapCutoff k D₀ = max 23603 (100 * k * (k + D₀ + 27))`. -/
def tightKSwapCutoff (k D₀ : ℕ) : ℕ :=
  20 * k * (k + D₀ + 31)

theorem tightKSwapCutoff_examples :
    tightKSwapCutoff 1 1 = 660 ∧ tightKSwapCutoff 2 3 = 1440 ∧ tightKSwapCutoff 3 3 = 2220 := by
  decide

/-- The tight cutoff is below the `κ = 85` cutoff for every `k`, `D₀`. -/
theorem tightKSwapCutoff_le_unconditional (k D₀ : ℕ) :
    tightKSwapCutoff k D₀ ≤ unconditionalKSwapCutoff k D₀ := by
  unfold tightKSwapCutoff unconditionalKSwapCutoff
  refine le_trans ?_ (le_max_right _ _)
  calc 20 * k * (k + D₀ + 31) ≤ 20 * k * (5 * (k + D₀ + 27)) :=
        Nat.mul_le_mul_left _ (by omega)
    _ = 100 * k * (k + D₀ + 27) := by ring

/-- The tight cutoff is below the old `κ = 14` cutoff for every `k`, `D₀`. -/
theorem tightKSwapCutoff_le_unconditional20 (k D₀ : ℕ) :
    tightKSwapCutoff k D₀ ≤ unconditionalKSwapCutoff20 k D₀ := by
  unfold tightKSwapCutoff unconditionalKSwapCutoff20
  exact le_trans (Nat.mul_le_mul_left _ (by omega)) (le_max_right _ _)

/-- **Tight zero-calculus exponential gap:** for `k ≥ 1`, `S ≥ tightKSwapCutoff k D₀` and
`3 ^ A < 2 ^ S`, `k * 3 ^ (D₀ + 1) * 2 ^ ((k - 1) * S / k) < 2 ^ S - 3 ^ A`. No case split on `A`
and no `23603` floor are needed, because the tight form has no floor. -/
theorem k_swap_tight_gap {k D₀ S A : ℕ}
    (hk : 1 ≤ k) (hS : tightKSwapCutoff k D₀ ≤ S) (h_lt : 3 ^ A < 2 ^ S) :
    k * 3 ^ (D₀ + 1) * 2 ^ ((k - 1) * S / k) < 2 ^ S - 3 ^ A := by
  unfold tightKSwapCutoff at hS
  set W := (k - 1) * S / k
  set m := S / k
  set q := m / 20
  have hm_ge : 20 * (k + D₀ + 31) ≤ m := by
    dsimp [m]
    apply (Nat.le_div_iff_mul_le hk).mpr
    linarith
  have hq_ge : k + D₀ + 31 ≤ q := by
    dsimp [q]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 20)).mpr (by linarith [hm_ge])
  have hm_le_sub : m ≤ S - W := div_le_sub_pred_mul_div hk
  have hW_le_S : W ≤ S := by
    dsimp [W]
    apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul_right S (Nat.sub_le k 1)
  have hS_le_20k : S ≤ 20 * k * (q + 1) := by
    have h1 : S < k * (m + 1) := by
      dsimp [m]
      have := Nat.lt_div_mul_add (a := S) (b := k) hk
      linarith
    have h2 : m < 20 * (q + 1) := by omega
    nlinarith
  have hS_le_pow : S ≤ 2 ^ q :=
    le_trans hS_le_20k (mul20k_succ_le_two_pow hk (by omega : k + 10 ≤ q))
  have hS14 : S ^ 14 ≤ 2 ^ (14 * q) := by
    calc S ^ 14 ≤ (2 ^ q) ^ 14 := Nat.pow_le_pow_left hS_le_pow 14
      _ = 2 ^ (14 * q) := by rw [← pow_mul, mul_comm]
  have hk_lt : k < 2 ^ k := QuasiBalancedRhinGap.lt_two_pow_self k
  have h3_D0 : 3 ^ (D₀ + 1) ≤ 2 ^ (2 * D₀ + 2) := by
    calc 3 ^ (D₀ + 1) ≤ 4 ^ (D₀ + 1) := Nat.pow_le_pow_left (by norm_num) (D₀ + 1)
      _ = (2 ^ 2) ^ (D₀ + 1) := by norm_num
      _ = 2 ^ (2 * D₀ + 2) := by rw [← pow_mul]; ring_nf
  have h_pref_lt : k * 3 ^ (D₀ + 1) < 2 ^ (k + 2 * D₀ + 2) := by
    calc k * 3 ^ (D₀ + 1)
        ≤ k * 2 ^ (2 * D₀ + 2) := Nat.mul_le_mul_left k h3_D0
      _ < 2 ^ k * 2 ^ (2 * D₀ + 2) := Nat.mul_lt_mul_of_pos_right hk_lt (by positivity)
      _ = 2 ^ (k + 2 * D₀ + 2) := by rw [← pow_add, ← add_assoc]
  have h_rhin := three_pow_le_gap_mul_tight A S h_lt
  have h_pow2_ub : 2 ^ S ≤ (2 ^ S - 3 ^ A) * (15 * 10 ^ 55 * S ^ 14 + 1) := by
    calc 2 ^ S = (2 ^ S - 3 ^ A) + 3 ^ A := (Nat.sub_add_cancel (le_of_lt h_lt)).symm
      _ ≤ (2 ^ S - 3 ^ A) + (2 ^ S - 3 ^ A) * (15 * 10 ^ 55 * S ^ 14) :=
          Nat.add_le_add_left h_rhin _
      _ = (2 ^ S - 3 ^ A) * (15 * 10 ^ 55 * S ^ 14) + (2 ^ S - 3 ^ A) * 1 := by
          rw [Nat.add_comm, Nat.mul_one]
      _ = (2 ^ S - 3 ^ A) * (15 * 10 ^ 55 * S ^ 14 + 1) := (Nat.mul_add _ _ _).symm
  have hK_le : (15 * 10 ^ 55 : ℕ) ≤ 2 ^ 187 := by norm_num
  have hKS1 : 15 * 10 ^ 55 * S ^ 14 + 1 ≤ 2 ^ (14 * q + 188) := by
    have hKS : 15 * 10 ^ 55 * S ^ 14 ≤ 2 ^ (14 * q + 187) := by
      calc 15 * 10 ^ 55 * S ^ 14
          ≤ 2 ^ 187 * 2 ^ (14 * q) := Nat.mul_le_mul hK_le hS14
        _ = 2 ^ (187 + 14 * q) := (pow_add 2 187 (14 * q)).symm
        _ = 2 ^ (14 * q + 187) := congrArg (2 ^ ·) (Nat.add_comm _ _)
    have h1 : 1 ≤ 2 ^ (14 * q + 187) := Nat.one_le_pow _ _ (by decide)
    calc 15 * 10 ^ 55 * S ^ 14 + 1
        ≤ 2 ^ (14 * q + 187) + 2 ^ (14 * q + 187) := Nat.add_le_add hKS h1
      _ = 2 ^ (14 * q + 187) * 2 := (Nat.mul_two _).symm
      _ = 2 ^ (14 * q + 188) := (pow_succ 2 _).symm
  have h_exp_le : (k + 2 * D₀ + 2) + W + (14 * q + 188) ≤ S := by
    have h_q_mul : 20 * q ≤ m := by omega
    have h_6q : k + 2 * D₀ + 190 ≤ 6 * q := by omega
    calc (k + 2 * D₀ + 2) + W + (14 * q + 188)
        = (k + 2 * D₀ + 190) + 14 * q + W := by ring
      _ ≤ 6 * q + 14 * q + W := by omega
      _ = 20 * q + W := by ring
      _ ≤ m + W := Nat.add_le_add_right h_q_mul W
      _ ≤ (S - W) + W := Nat.add_le_add_right hm_le_sub W
      _ = S := Nat.sub_add_cancel hW_le_S
  have h_mul_lt : k * 3 ^ (D₀ + 1) * 2 ^ W * (15 * 10 ^ 55 * S ^ 14 + 1) <
      (2 ^ S - 3 ^ A) * (15 * 10 ^ 55 * S ^ 14 + 1) := by
    calc k * 3 ^ (D₀ + 1) * 2 ^ W * (15 * 10 ^ 55 * S ^ 14 + 1)
        ≤ k * 3 ^ (D₀ + 1) * 2 ^ W * 2 ^ (14 * q + 188) := Nat.mul_le_mul_left _ hKS1
      _ < (2 ^ (k + 2 * D₀ + 2) * 2 ^ W) * 2 ^ (14 * q + 188) := by
          apply Nat.mul_lt_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2))
          exact Nat.mul_lt_mul_of_pos_right h_pref_lt (Nat.pow_pos (by decide : 0 < 2))
      _ = 2 ^ ((k + 2 * D₀ + 2) + W + (14 * q + 188)) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h_exp_le
      _ ≤ (2 ^ S - 3 ^ A) * (15 * 10 ^ 55 * S ^ 14 + 1) := h_pow2_ub
  exact Nat.lt_of_mul_lt_mul_right h_mul_lt

set_option exponentiation.threshold 1000 in
/-- Non-vacuity of `k_swap_tight_gap` at the cutoff `tightKSwapCutoff 1 1 = 660`, far below the
old floor `23603`: `(k, D₀, S, A) = (1, 1, 660, 416)` with `3 ^ 416 < 2 ^ 660`. -/
example : 1 * 3 ^ (1 + 1) * 2 ^ ((1 - 1) * 660 / 1) < 2 ^ 660 - 3 ^ 416 :=
  k_swap_tight_gap (k := 1) (D₀ := 1) (S := 660) (A := 416) le_rfl (by decide) (by norm_num)

private lemma periodic_csw_pow_lt' {S k : ℕ} {q : ℕ → ℕ} {w w' : ℕ → Bool}
    (x : ℕ → ℕ) (hx_pos : ∀ n, 1 ≤ x n) (h_per : ∀ n, x (n + S) = x n)
    (h_step : ∀ n, IsCollatzStep (w n) (x n) (x (n + 1)))
    (hcsw : IsCircularKSwap S k q w w') :
    3 ^ (onesTotal S w) < 2 ^ S := by
  have hS1 : 1 ≤ S := by have := hcsw.hsw.hk; have := hcsw.hsw.hq_lt_S 0 (by omega); omega
  have h_eq := collatz_block_eq_wordC S w x (fun n _ => h_step n)
  rw [show x S = x 0 by simpa using h_per 0] at h_eq
  have hC_pos : 1 ≤ wordC S w := by
    have hq0 := hcsw.hsw.hq_lt_S 0 hcsw.hsw.hk
    have hsw0 := hcsw.h_swap 0 hcsw.hsw.hk
    unfold wordC
    rcases hsw0 with ⟨ht, _, _, _⟩ | ⟨_, ht, _, _⟩
    · refine le_trans ?_
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hq0))
      simp only [ht, ↓reduceIte]
      exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))
    · have hw_mod : w ((q 0 + 1) % S) = true := by
        rcases lt_or_ge (q 0 + 1) S with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt]; exact ht
        · have heq : q 0 + 1 = 0 + S := by omega
          rw [heq, Nat.add_mod_right, Nat.zero_mod]
          rw [← hcsw.h_per_w 0, ← heq]
          exact ht
      refine le_trans ?_
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.mod_lt (q 0 + 1) hS1)))
      simp only [hw_mod, ↓reduceIte]
      exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))
  have hx0_pos : 0 < x 0 := hx_pos 0
  have h_mul : 3 ^ (onesTotal S w) * x 0 < 2 ^ S * x 0 := by
    calc 3 ^ (onesTotal S w) * x 0
        < 3 ^ (onesTotal S w) * x 0 + wordC S w := Nat.lt_add_of_pos_right hC_pos
      _ = 2 ^ S * x 0 := h_eq.symm
  exact (Nat.mul_lt_mul_right hx0_pos).mp h_mul

/-- **Tight-cutoff circular `k`-swap exclusion:** companion of
`no_periodic_circular_k_swap_cycle_20k_cutoff_unconditional` and
`no_periodic_circular_k_swap_cycle_poly_cutoff_unconditional` with the single cutoff
`tightKSwapCutoff k (2 * D₀ + 1) = 20 * k * (k + 2 * D₀ + 32)`, which is below both old cutoffs. -/
theorem no_periodic_circular_k_swap_cycle_tight_cutoff
    (S k r D₀ : ℕ) (q : ℕ → ℕ)
    (hS : tightKSwapCutoff k (2 * D₀ + 1) ≤ S)
    (x : ℕ → ℕ) (hx_pos : ∀ n, 1 ≤ x n)
    (h_per : ∀ n, x (n + S) = x n)
    (w : ℕ → Bool)
    (h_step : ∀ n, IsCollatzStep (w n) (x n) (x (n + 1)))
    (hcsw : IsCircularKSwap S k q w (fun n => w (n + r)))
    (h_disc : HasUpperDiscrepancy S (onesTotal S w) D₀ w) :
    False := by
  have h_lt := periodic_csw_pow_lt' x hx_pos h_per h_step hcsw
  have h_gap := k_swap_tight_gap hcsw.hsw.hk hS h_lt
  rw [show (2 * D₀ + 1) + 1 = 2 * D₀ + 2 by omega] at h_gap
  exact no_periodic_circular_k_swap_cycle S k r D₀ q x hx_pos h_per w h_step hcsw h_disc h_gap

/-! ### 6. `UnconditionalCycles` companion: quasi-balanced `k`-swap exponential bound -/

/-- **Tight quasi-balanced `k`-swap exponential bound:** companion of
`quasi_balanced_k_swap_cycle_exp_bound` with `15 * 10 ^ 55 * S ^ 14 + 1` in place of
`11801 ^ 28 * S ^ 85 + 1`. The hypotheses describe a hypothetical nontrivial cycle, so they
cannot be witnessed; the comparison of the two right-hand sides is the `example` below. -/
theorem quasi_balanced_k_swap_cycle_exp_bound_tight (S x r k D₀ : ℕ)
    (hS : 1 ≤ S) (hx : 1 ≤ x) (hk : 1 ≤ k)
    (hcyc : CollatzLean.iterShortcut S x = x)
    (hnontriv : ¬ (x = 1 ∨ x = 2))
    (hdisc : CollatzLean.HasWordDiscrepancy D₀ (CollatzLean.parityVec S x))
    (hswap : CollatzLean.CircularKSwapBlocks k (CollatzLean.parityVec S x)
      (CollatzLean.rotateWordLeft r (CollatzLean.parityVec S x))) :
    2 * k ≤ S ∧
    2 ^ ((S + k - 1) / k) ≤ k * 3 ^ D₀ * (15 * 10 ^ 55 * S ^ 14 + 1) ∧
    2 ^ (S / k) ≤ k * 3 ^ D₀ * (15 * 10 ^ 55 * S ^ 14 + 1) :=
  CollatzLean.scaledRhinForm_quasi_balanced_k_swap_bound
    CollatzAnalytic.scaledRhinForm23_kappa14_tight_small S x r k D₀ hS hx hk hcyc hnontriv
    hdisc hswap

/-- The tight right-hand side is smaller than the `κ = 85` one for every `S ≥ 1`. -/
example (S : ℕ) (hS : 1 ≤ S) : 15 * 10 ^ 55 * S ^ 14 + 1 ≤ 11801 ^ 28 * S ^ 85 + 1 := by
  have h1 : S ^ 14 ≤ S ^ 85 := Nat.pow_le_pow_right hS (by decide)
  have h2 : (15 * 10 ^ 55 : ℕ) ≤ 11801 ^ 28 := by norm_num
  exact Nat.succ_le_succ (Nat.mul_le_mul h2 h1)

end CollatzAnalytic.TightConstantCompanions

#print axioms CollatzAnalytic.TightConstantCompanions.three_pow_le_gap_mul_tight
#print axioms CollatzAnalytic.TightConstantCompanions.effective_tight_split_scale_runs_no_cycle
#print axioms CollatzAnalytic.TightConstantCompanions.effective_tight_split_scale_no_cycle
#print axioms CollatzAnalytic.TightConstantCompanions.effective_tight_cascade_no_cycle
#print axioms CollatzAnalytic.TightConstantCompanions.effective_tight_biradix_peel_no_cycle
#print axioms CollatzAnalytic.TightConstantCompanions.perron_cycle_root_tight_repulsion
#print axioms CollatzAnalytic.TightConstantCompanions.tailOnes_no_cycle_tight
#print axioms CollatzAnalytic.TightConstantCompanions.integer_cycle_tight_floor_contradiction
#print axioms CollatzAnalytic.TightConstantCompanions.k_swap_tight_gap
#print axioms CollatzAnalytic.TightConstantCompanions.no_periodic_circular_k_swap_cycle_tight_cutoff
#print axioms CollatzAnalytic.TightConstantCompanions.quasi_balanced_k_swap_cycle_exp_bound_tight
