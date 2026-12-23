/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.MeanInequalities
import CollatzAnalytic.TruncatedSubshiftKirchhoffBase
import CollatzAnalytic.GeneralPrimeKirchhoffSlopeDichotomyBase

/-!
# Truncated `0^A`-Free Subshift Kirchhoff Operator & Volume-Obstruction Dichotomy (`#626`)

Completes Wall 3 Track **W3-C** and Wall 1 Track **W1-B** unconditionally (`0` extra axioms, zero
`sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides) on top of
`TruncatedSubshiftKirchhoffBase` and `GeneralPrimeKirchhoffSlopeDichotomyBase`:

1. **Universal `r`-Step Rank-`1` Nilpotency, Odd-`c` Conjugacy, & `L^2` Pythagoras (`∀ A ≥ 1, r ≥ 1, s > 0, 3 ∤ c`).**
2. **Pointwise Dominance by `#624` (`truncKirchhoffOp_le_full`).**
3. **Sharp W1-B Subshift Backward-Volume Obstruction Dichotomy (`A ≤ 3` vs. `A ≥ 4`):**
   - For `A ∈ {1, 2, 3}` and all `s ∈ (0, 1]`, `λ_3^{(A)}(s) < 1`.
   - For every `A ≥ 4`, unique `s_*(A) ∈ (0, 1)` with `3 / 5 < s_*(4) < 2 / 3` and `s_*(A) → 1`.
4. **Principal Declaration `#626`:**
   `truncated_subshift_kirchhoff_nilpotency_and_volume_obstruction_core` (`collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.TruncatedSubshiftKirchhoffCore

open scoped BigOperators
open Filter
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.TwoPowOrderModThreePowLTEBase
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.ModThreePowMartingaleOrthogonalityAndSingularityCore
open CollatzAnalytic.KirchhoffOperatorNilpotencyBase
open CollatzAnalytic.KirchhoffOperatorNilpotencyCore
open CollatzAnalytic.ParametricKirchhoffOperatorBase
open CollatzAnalytic.TruncatedSubshiftKirchhoffBase
open CollatzAnalytic.GeneralPrimeKirchhoffOperatorBase
open CollatzAnalytic.GeneralPrimeKirchhoffSlopeDichotomyBase

/-! ## 1. Universal `r`-Step Rank-`1` Nilpotency, Fixed Point, & `L^2` Pythagoras -/

private lemma truncKirchhoffOp_one_pos_one_formula (s : ℝ) (A : ℕ) (f : ℕ → ℝ) (y : ℕ) :
    truncKirchhoffOp 1 s A 1 f y =
      ((1 / 3 : ℝ) * ∑ a ∈ Finset.Icc 1 A,
        if (2 : ℤ) ^ a * ((y % 3 : ℕ) : ℤ) % 3 = 1 then 2 * truncStepWeight s a else 0) *
      coprimeMean 1 f := by
  have hc1 : coprimeClasses 1 = {1, 2} := by decide
  have hmean : coprimeMean 1 f = (f 1 + f 2) / 2 := by
    unfold coprimeMean; rw [hc1, Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num
  have hr3 : (Finset.range 3 : Finset ℕ) = {0, 1, 2} := by decide
  rw [hmean]; unfold truncKirchhoffOp; dsimp only
  rw [pow_one, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hr3, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  have hym : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  have he : ∀ j : ℕ, ((2 : ℤ) ^ a * (((y % 3 : ℕ) : ℤ) + (j : ℤ) * 3) - 1) =
      ((2 : ℤ) ^ a * ((y % 3 : ℕ) : ℤ) - 1) + 3 * ((j : ℤ) * (2 : ℤ) ^ a) := fun _ => by ring
  have hmod3 : ∀ j : ℕ, ((2 : ℤ) ^ a * (((y % 3 : ℕ) : ℤ) + (j : ℤ) * 3) - 1) % 3 =
      ((2 : ℤ) ^ a * ((y % 3 : ℕ) : ℤ) - 1) % 3 := fun j => by rw [he j]; omega
  have hdiv : ∀ j : ℕ, ((2 : ℤ) ^ a * (((y % 3 : ℕ) : ℤ) + (j : ℤ) * 3) - 1) / 3 =
      ((2 : ℤ) ^ a * ((y % 3 : ℕ) : ℤ) - 1) / 3 + (j : ℤ) * (2 : ℤ) ^ a := fun j => by
    rw [he j, Int.add_mul_ediv_left _ _ (by decide : (3 : ℤ) ≠ 0)]
  set q₀ : ℤ := (((2 : ℤ) ^ a * ((y % 3 : ℕ) : ℤ) - 1) / 3) % 3
  have hq0 : q₀ = 0 ∨ q₀ = 1 ∨ q₀ = 2 := by omega
  have hxm : ∀ j : ℕ, intModThreePow 1 (((2 : ℤ) ^ a * (((y % 3 : ℕ) : ℤ) + (j : ℤ) * 3) - 1) / 3) =
      ((q₀ + (j : ℤ) * ((2 : ℤ) ^ a % 3)) % 3).toNat := fun j => by
    unfold intModThreePow; rw [pow_one, hdiv j]; congr 1; dsimp [q₀]
    have hmul : ((j : ℤ) * (2 : ℤ) ^ a) % 3 = ((j : ℤ) * ((2 : ℤ) ^ a % 3)) % 3 := by
      rw [Int.mul_emod, Int.mul_emod (j : ℤ) ((2 : ℤ) ^ a % 3), Int.emod_emod]
    calc (((2 : ℤ) ^ a * ((y % 3 : ℕ) : ℤ) - 1) / 3 + (j : ℤ) * (2 : ℤ) ^ a) % 3
        = ((((2 : ℤ) ^ a * ((y % 3 : ℕ) : ℤ) - 1) / 3) % 3 + ((j : ℤ) * (2 : ℤ) ^ a) % 3) % 3 :=
          Int.add_emod _ _ _
      _ = (((((2 : ℤ) ^ a * ((y % 3 : ℕ) : ℤ) - 1) / 3) % 3) % 3 +
            ((j : ℤ) * ((2 : ℤ) ^ a % 3)) % 3) % 3 := by rw [Int.emod_emod, hmul]
      _ = ((((2 : ℤ) ^ a * ((y % 3 : ℕ) : ℤ) - 1) / 3) % 3 +
            (j : ℤ) * ((2 : ℤ) ^ a % 3)) % 3 := (Int.add_emod _ _ _).symm
  simp only [pow_one]
  rw [hmod3 0, hmod3 1, hmod3 2, hxm 0, hxm 1, hxm 2]
  have hprod : ((2 : ℤ) ^ a * ((y % 3 : ℕ) : ℤ)) % 3 =
      ((2 : ℤ) ^ a % 3 * ((y % 3 : ℕ) : ℤ)) % 3 := by
    have hye : ((y % 3 : ℕ) : ℤ) % 3 = ((y % 3 : ℕ) : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [Int.mul_emod, hye]
  have hsub : ((2 : ℤ) ^ a * ((y % 3 : ℕ) : ℤ) - 1) % 3 =
      ((2 : ℤ) ^ a % 3 * ((y % 3 : ℕ) : ℤ) - 1) % 3 := by
    rw [Int.sub_emod, hprod, ← Int.sub_emod]
  rw [hprod, hsub]
  rcases two_pow_int_mod_three a with h2 | h2 <;> rcases hym with hy | hy | hy <;>
    (rw [h2, hy]; simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat])
  all_goals try (norm_num; done)
  all_goals
    rcases hq0 with hq | hq | hq <;> rw [hq] <;> norm_num <;> ring

private lemma truncKirchhoffOp_one_rank_one {c : ℤ} {s : ℝ} {A : ℕ} (hc : c % 3 ≠ 0)
    (f : ℕ → ℝ) (y : ℕ) :
    truncKirchhoffOp c s A 1 f y = truncKirchhoffOp c s A 1 (fun _ => 1) y * coprimeMean 1 f := by
  have hmean1 : coprimeMean 1 (fun _ => (1 : ℝ)) = 1 := by
    have hc1 : coprimeClasses 1 = {1, 2} := by decide
    simp [coprimeMean, hc1]
  by_cases hy3 : y % 3 = 0
  · rw [truncKirchhoffOp_zero_of_dvd_three (by decide : 1 ≤ 1) hc hy3,
      truncKirchhoffOp_zero_of_dvd_three (by decide : 1 ≤ 1) hc hy3, zero_mul]
  · have hz_conj : ∀ w : ℕ, w < 3 → w % 3 ≠ 0 → ∃ u : ℕ, mulModThreePow c 1 u = w := by
      intro w hw hw3
      have hcm : c % 3 = 1 ∨ c % 3 = 2 := by omega
      have hwm : w = 1 ∨ w = 2 := by omega
      rcases hcm with h1 | h1 <;> rcases hwm with h2 | h2
      · exact ⟨1, by unfold mulModThreePow intModThreePow; omega⟩
      · exact ⟨2, by unfold mulModThreePow intModThreePow; omega⟩
      · exact ⟨2, by unfold mulModThreePow intModThreePow; omega⟩
      · exact ⟨1, by unfold mulModThreePow intModThreePow; omega⟩
    obtain ⟨u, hu⟩ := hz_conj (y % 3) (Nat.mod_lt y (by decide)) (by omega)
    rw [← truncKirchhoffOp_mod_eq c s A 1 f y, ← truncKirchhoffOp_mod_eq c s A 1 (fun _ => 1) y,
      show y % 3 ^ 1 = y % 3 by simp, ← hu,
      truncKirchhoffOp_odd_c_conjugacy (by decide : 1 ≤ 1) hc f u,
      truncKirchhoffOp_odd_c_conjugacy (by decide : 1 ≤ 1) hc (fun _ => 1) u,
      truncKirchhoffOp_one_pos_one_formula s A (fun x => f (mulModThreePow c 1 x)) u,
      truncKirchhoffOp_one_pos_one_formula s A (fun _ => 1) u,
      hmean1, mul_one, coprimeMean_conj (by decide : 1 ≤ 1) hc f]

lemma truncKirchhoffOp_preserves_coprimeMean_scaled {c : ℤ} {s : ℝ} {A : ℕ}
    (hs : 0 < s) (hc : c % 3 ≠ 0) :
    ∀ {r : ℕ}, 1 ≤ r → ∀ f : ℕ → ℝ,
      coprimeMean r (truncKirchhoffOp c s A r f) = truncKirchhoffEigenval A s * coprimeMean r f
  | 0, hr, _ => by omega
  | 1, _, f => by
      have hc1 : coprimeClasses 1 = {1, 2} := by decide
      have hconj : coprimeMean 1 (fun x => truncKirchhoffOp c s A 1 f (mulModThreePow c 1 x)) =
          coprimeMean 1 (truncKirchhoffOp 1 s A 1 (fun z => f (mulModThreePow c 1 z))) := by
        unfold coprimeMean; exact congrArg (fun t => t / ((coprimeClasses 1).card : ℝ))
          (Finset.sum_congr rfl fun x _ => truncKirchhoffOp_odd_c_conjugacy (by decide) hc f x)
      rw [← coprimeMean_conj (by decide : 1 ≤ 1) hc (truncKirchhoffOp c s A 1 f), hconj]
      change (∑ y ∈ coprimeClasses 1, truncKirchhoffOp 1 s A 1 (fun z => f (mulModThreePow c 1 z)) y) /
          ((coprimeClasses 1).card : ℝ) = truncKirchhoffEigenval A s * coprimeMean 1 f
      rw [hc1, Finset.sum_insert (by simp), Finset.sum_singleton,
        truncKirchhoffOp_one_pos_one_formula s A _ 1, truncKirchhoffOp_one_pos_one_formula s A _ 2,
        coprimeMean_conj (by decide : 1 ≤ 1) hc f, truncKirchhoffEigenval_eq_sum A hs]
      have hcard : (({1, 2} : Finset ℕ).card : ℝ) = 2 := by norm_num
      rw [hcard, ← add_mul, ← mul_add, ← Finset.sum_add_distrib]
      have hpair : ∀ a ∈ Finset.Icc 1 A,
          (if (2 : ℤ) ^ a * ((1 % 3 : ℕ) : ℤ) % 3 = 1 then 2 * truncStepWeight s a else 0) +
          (if (2 : ℤ) ^ a * ((2 % 3 : ℕ) : ℤ) % 3 = 1 then 2 * truncStepWeight s a else 0) =
          2 * truncStepWeight s a := fun a _ => by
        rcases two_pow_int_mod_three a with h | h <;> simp [Int.mul_emod, h]
      rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum]; ring
  | m + 2, _, f => by
      rw [← coprimeMean_fibreAvg (by omega : 1 ≤ m + 1) (truncKirchhoffOp c s A (m + 2) f)]
      have hcomm : coprimeMean (m + 1) (fibreAvg (m + 2) (truncKirchhoffOp c s A (m + 2) f)) =
          coprimeMean (m + 1) (truncKirchhoffOp c s A (m + 1) (fibreAvg (m + 2) f)) := by
        unfold coprimeMean; congr 1
        exact Finset.sum_congr rfl fun y _ => fibreAvg_truncKirchhoffOp_eq (by omega) f y
      rw [hcomm, truncKirchhoffOp_preserves_coprimeMean_scaled hs hc (by omega : 1 ≤ m + 1),
        coprimeMean_fibreAvg (by omega : 1 ≤ m + 1) f]

private lemma fibreAvg_iterate_truncKirchhoffOp {c : ℤ} {s : ℝ} {A r : ℕ} (hr : 2 ≤ r) :
    ∀ n : ℕ, ∀ f : ℕ → ℝ, ∀ y : ℕ,
      fibreAvg r ((truncKirchhoffOp c s A r)^[n] f) y =
        ((truncKirchhoffOp c s A (r - 1))^[n] (fibreAvg r f)) y
  | 0, _, _ => rfl
  | n + 1, f, y => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        fibreAvg_truncKirchhoffOp_eq hr]
      rw [show fibreAvg r ((truncKirchhoffOp c s A r)^[n] f) =
        (truncKirchhoffOp c s A (r - 1))^[n] (fibreAvg r f) from
        funext (fibreAvg_iterate_truncKirchhoffOp hr n f)]

/-- **Universal `r`-Step Rank-`1` Nilpotency (`∀ A ≥ 1, ∀ r ≥ 1, ∀ s > 0, ∀ 3 ∤ c`).** -/
theorem truncKirchhoffOp_iterate_r_eq_rank_one {c : ℤ} {s : ℝ} {A : ℕ}
    (hA : 1 ≤ A) (hs : 0 < s) (hc : c % 3 ≠ 0) :
    ∀ r : ℕ, 1 ≤ r → ∀ f : ℕ → ℝ, ∀ y : ℕ,
      ((truncKirchhoffOp c s A r)^[r] f) y =
        (truncKirchhoffEigenval A s) ^ r * truncKirchhoffWeight c s A r y * coprimeMean r f
  | 0, hr, _, _ => by omega
  | 1, _, f, y => by
      unfold truncKirchhoffWeight; simp only [Function.iterate_one, pow_one]
      have hne : truncKirchhoffEigenval A s ≠ 0 := (truncKirchhoffEigenval_pos hA hs).ne'
      rw [truncKirchhoffOp_one_rank_one hc f y]; field_simp [hne]
  | m + 2, _, f, y => by
      have hstep : ∀ g : ℕ → ℝ,
          ((truncKirchhoffOp c s A (m + 2))^[m + 2] g) y =
            truncKirchhoffOp c s A (m + 2)
              ((truncKirchhoffOp c s A (m + 1))^[m + 1] (fibreAvg (m + 2) g)) y := fun g => by
        rw [Function.iterate_succ_apply', truncKirchhoffOp_eq_of_fibreAvg (by omega : 2 ≤ m + 2)]
        rw [show fibreAvg (m + 2) ((truncKirchhoffOp c s A (m + 2))^[m + 1] g) =
          (truncKirchhoffOp c s A (m + 1))^[m + 1] (fibreAvg (m + 2) g) from
          funext (fibreAvg_iterate_truncKirchhoffOp (by omega : 2 ≤ m + 2) (m + 1) g)]
      have hih_f := fun z =>
        truncKirchhoffOp_iterate_r_eq_rank_one hA hs hc (m + 1) (by omega) (fibreAvg (m + 2) f) z
      have hih_1 := fun z =>
        truncKirchhoffOp_iterate_r_eq_rank_one hA hs hc (m + 1) (by omega) (fibreAvg (m + 2) (fun _ => 1)) z
      have hmean_1 : coprimeMean (m + 1) (fibreAvg (m + 2) (fun _ => (1 : ℝ))) = 1 := by
        have : fibreAvg (m + 2) (fun _ => (1 : ℝ)) = fun _ => 1 := by funext x; unfold fibreAvg; ring
        rw [this]; unfold coprimeMean
        have hne : ((coprimeClasses (m + 1)).card : ℝ) ≠ 0 := by rw [coprimeClasses_card (by omega)]; positivity
        simp [Finset.sum_const, nsmul_eq_mul, hne]
      have hf1 : ((truncKirchhoffOp c s A (m + 2))^[m + 2] f) y =
          (truncKirchhoffEigenval A s) ^ (m + 1) * coprimeMean (m + 2) f *
            truncKirchhoffOp c s A (m + 2) (truncKirchhoffWeight c s A (m + 1)) y := by
        rw [hstep f, show (truncKirchhoffOp c s A (m + 1))^[m + 1] (fibreAvg (m + 2) f) =
          fun z => ((truncKirchhoffEigenval A s) ^ (m + 1) * coprimeMean (m + 2) f) *
            truncKirchhoffWeight c s A (m + 1) z from
          funext fun z => by rw [hih_f z, coprimeMean_fibreAvg (by omega : 1 ≤ m + 1) f]; ring,
          truncKirchhoffOp_smul]
      have h11 : ((truncKirchhoffOp c s A (m + 2))^[m + 2] (fun _ => 1)) y =
          (truncKirchhoffEigenval A s) ^ (m + 1) *
            truncKirchhoffOp c s A (m + 2) (truncKirchhoffWeight c s A (m + 1)) y := by
        rw [hstep (fun _ => 1), show (truncKirchhoffOp c s A (m + 1))^[m + 1] (fibreAvg (m + 2) (fun _ => 1)) =
          fun z => (truncKirchhoffEigenval A s) ^ (m + 1) * truncKirchhoffWeight c s A (m + 1) z from
          funext fun z => by rw [hih_1 z, hmean_1, mul_one], truncKirchhoffOp_smul]
      have hne : (truncKirchhoffEigenval A s) ^ (m + 2) ≠ 0 :=
        pow_ne_zero _ (truncKirchhoffEigenval_pos hA hs).ne'
      unfold truncKirchhoffWeight; rw [hf1, h11, inv_pow]; field_simp [hne]

theorem truncKirchhoffWeight_odd_c_conjugacy {c : ℤ} {s : ℝ} {A r : ℕ}
    (hr : 1 ≤ r) (hc : c % 3 ≠ 0) (y : ℕ) :
    truncKirchhoffWeight c s A r (mulModThreePow c r y) = truncKirchhoffWeight 1 s A r y := by
  unfold truncKirchhoffWeight
  rw [truncKirchhoffOp_iterate_odd_c_conjugacy hr hc r (fun _ => 1) y]

lemma truncKirchhoffWeight_mod_eq (c : ℤ) (s : ℝ) (A : ℕ) {r : ℕ} (hr : 1 ≤ r) (y : ℕ) :
    truncKirchhoffWeight c s A r (y % 3 ^ r) = truncKirchhoffWeight c s A r y := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  unfold truncKirchhoffWeight; rw [Function.iterate_succ_apply', truncKirchhoffOp_mod_eq]

lemma coprimeMean_truncKirchhoffWeight {c : ℤ} {s : ℝ} {A r : ℕ}
    (hA : 1 ≤ A) (hs : 0 < s) (hr : 1 ≤ r) (hc : c % 3 ≠ 0) :
    coprimeMean r (truncKirchhoffWeight c s A r) = 1 := by
  have hiter : ∀ n : ℕ, ∀ f : ℕ → ℝ,
      coprimeMean r ((truncKirchhoffOp c s A r)^[n] f) =
        (truncKirchhoffEigenval A s) ^ n * coprimeMean r f := fun n => by
    induction n with
    | zero => intro f; simp
    | succ m ih => intro f; rw [Function.iterate_succ_apply',
        truncKirchhoffOp_preserves_coprimeMean_scaled hs hc hr, ih, pow_succ']; ring
  have h1 : coprimeMean r (fun _ => (1 : ℝ)) = 1 := by
    unfold coprimeMean
    have hne : ((coprimeClasses r).card : ℝ) ≠ 0 := by rw [coprimeClasses_card hr]; positivity
    simp [Finset.sum_const, nsmul_eq_mul, hne]
  have hne : (truncKirchhoffEigenval A s) ^ r ≠ 0 :=
    pow_ne_zero _ (truncKirchhoffEigenval_pos hA hs).ne'
  unfold truncKirchhoffWeight coprimeMean
  rw [← Finset.mul_sum, mul_div_assoc]
  change (truncKirchhoffEigenval A s)⁻¹ ^ r * coprimeMean r ((truncKirchhoffOp c s A r)^[r] (fun _ => 1)) = 1
  rw [hiter, h1, mul_one, inv_pow, inv_mul_cancel₀ hne]

theorem truncKirchhoffWeight_fixed {c : ℤ} {s : ℝ} {A r : ℕ}
    (hA : 1 ≤ A) (hs : 0 < s) (hr : 1 ≤ r) (hc : c % 3 ≠ 0) (y : ℕ) :
    truncKirchhoffOp c s A r (truncKirchhoffWeight c s A r) y =
      truncKirchhoffEigenval A s * truncKirchhoffWeight c s A r y := by
  have hcomm : ((truncKirchhoffOp c s A r)^[r] (truncKirchhoffOp c s A r (fun _ => 1))) y =
      truncKirchhoffOp c s A r ((truncKirchhoffOp c s A r)^[r] (fun _ => 1)) y := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  have hrk := truncKirchhoffOp_iterate_r_eq_rank_one hA hs hc r hr (truncKirchhoffOp c s A r (fun _ => 1)) y
  have hm1 : coprimeMean r (truncKirchhoffOp c s A r (fun _ => 1)) = truncKirchhoffEigenval A s := by
    rw [truncKirchhoffOp_preserves_coprimeMean_scaled hs hc hr]
    have hne : ((coprimeClasses r).card : ℝ) ≠ 0 := by rw [coprimeClasses_card hr]; positivity
    simp [coprimeMean, Finset.sum_const, nsmul_eq_mul, hne]
  rw [hm1] at hrk
  have hne : (truncKirchhoffEigenval A s) ^ r ≠ 0 :=
    pow_ne_zero _ (truncKirchhoffEigenval_pos hA hs).ne'
  unfold truncKirchhoffWeight; rw [truncKirchhoffOp_smul, ← hcomm, hrk, inv_pow]
  have hw_def : truncKirchhoffWeight c s A r y =
      (truncKirchhoffEigenval A s ^ r)⁻¹ * ((truncKirchhoffOp c s A r)^[r] (fun _ => 1) y) := by
    unfold truncKirchhoffWeight; rw [inv_pow]
  rw [hw_def]; field_simp [hne]

theorem truncKirchhoffWeight_fibreAvg {c : ℤ} {s : ℝ} {A r : ℕ}
    (hA : 1 ≤ A) (hs : 0 < s) (hr : 1 ≤ r) (hc : c % 3 ≠ 0) (y : ℕ) :
    fibreAvg (r + 1) (truncKirchhoffWeight c s A (r + 1)) y = truncKirchhoffWeight c s A r y := by
  have h1 : fibreAvg (r + 1) (fun _ => (1 : ℝ)) = fun _ => 1 := by funext x; unfold fibreAvg; ring
  have hiter : ((truncKirchhoffOp c s A r)^[r + 1] (fun _ => 1)) y =
      truncKirchhoffEigenval A s * ((truncKirchhoffOp c s A r)^[r] (fun _ => 1)) y := by
    rw [Function.iterate_succ_apply']
    have hfix := truncKirchhoffWeight_fixed hA hs hr hc y
    unfold truncKirchhoffWeight at hfix; rw [truncKirchhoffOp_smul] at hfix
    have hmul := congr_arg ((truncKirchhoffEigenval A s) ^ r * ·) hfix
    have hne : (truncKirchhoffEigenval A s) ^ r ≠ 0 :=
      pow_ne_zero _ (truncKirchhoffEigenval_pos hA hs).ne'
    simp only [inv_pow] at hmul
    field_simp [hne] at hmul
    linarith only [hmul]
  have hne : truncKirchhoffEigenval A s ≠ 0 := (truncKirchhoffEigenval_pos hA hs).ne'
  unfold truncKirchhoffWeight
  rw [fibreAvg_smul, fibreAvg_iterate_truncKirchhoffOp (by omega : 2 ≤ r + 1) (r + 1) (fun _ => 1) y,
    Nat.add_sub_cancel, h1, hiter, pow_succ']; field_simp [hne]

theorem truncKirchhoffWeight_l2_pythagoras {c : ℤ} {s : ℝ} {A : ℕ}
    (hA : 1 ≤ A) (hs : 0 < s) (hc : c % 3 ≠ 0) {r : ℕ} (hr : 1 ≤ r) :
    coprimeMean r (fun y => (truncKirchhoffWeight c s A r y) ^ 2) =
      coprimeMean 1 (fun y => (truncKirchhoffWeight c s A 1 y) ^ 2) +
        ∑ j ∈ Finset.Icc 2 r, coprimeMean j (fun y => (truncTopTritFluc c s A j y) ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩; clear hr
  induction m with
  | zero => simp
  | succ n ih =>
      have hcross : ∑ y ∈ coprimeClasses (n + 2),
          truncKirchhoffWeight c s A (n + 1) y * truncTopTritFluc c s A (n + 2) y = 0 := by
        rw [sum_coprimeClasses_succ (by omega : 1 ≤ n + 1)]
        refine Finset.sum_eq_zero fun y₀ hy₀ => ?_
        have hm1 : truncKirchhoffWeight c s A (n + 1) (y₀ + 3 ^ (n + 1)) =
            truncKirchhoffWeight c s A (n + 1) y₀ := by
          rw [← truncKirchhoffWeight_mod_eq c s A (by omega), Nat.add_mod_right,
            truncKirchhoffWeight_mod_eq c s A (by omega)]
        have hm2 : truncKirchhoffWeight c s A (n + 1) (y₀ + 2 * 3 ^ (n + 1)) =
            truncKirchhoffWeight c s A (n + 1) y₀ := by
          rw [← truncKirchhoffWeight_mod_eq c s A (by omega), Nat.add_mul_mod_self_right,
            truncKirchhoffWeight_mod_eq c s A (by omega)]
        have hfa := truncKirchhoffWeight_fibreAvg hA hs (by omega : 1 ≤ n + 1) hc y₀
        unfold fibreAvg at hfa
        rw [Nat.add_sub_cancel, Nat.mod_eq_of_lt (mem_coprimeClasses_iff.mp hy₀).1] at hfa
        unfold truncTopTritFluc; simp only [show n + 2 - 1 = n + 1 by omega]; rw [hm1, hm2]
        have hs0 : (truncKirchhoffWeight c s A (n + 2) y₀ - truncKirchhoffWeight c s A (n + 1) y₀) +
            (truncKirchhoffWeight c s A (n + 2) (y₀ + 3 ^ (n + 1)) - truncKirchhoffWeight c s A (n + 1) y₀) +
            (truncKirchhoffWeight c s A (n + 2) (y₀ + 2 * 3 ^ (n + 1)) - truncKirchhoffWeight c s A (n + 1) y₀) = 0 := by
          linarith only [hfa]
        linarith only [mul_eq_zero_of_right (truncKirchhoffWeight c s A (n + 1) y₀) hs0]
      have hsq : ∀ y : ℕ, (truncKirchhoffWeight c s A (n + 2) y) ^ 2 =
          (truncKirchhoffWeight c s A (n + 1) y) ^ 2 +
          2 * (truncKirchhoffWeight c s A (n + 1) y * truncTopTritFluc c s A (n + 2) y) +
          (truncTopTritFluc c s A (n + 2) y) ^ 2 := fun y => by
        unfold truncTopTritFluc; simp only [show n + 2 - 1 = n + 1 by omega]; ring
      have hlift : ∑ y ∈ coprimeClasses (n + 2), (truncKirchhoffWeight c s A (n + 1) y) ^ 2 =
          3 * ∑ y₀ ∈ coprimeClasses (n + 1), (truncKirchhoffWeight c s A (n + 1) y₀) ^ 2 := by
        rw [sum_coprimeClasses_succ (by omega : 1 ≤ n + 1), Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₀ _ => ?_
        have hm1 : truncKirchhoffWeight c s A (n + 1) (y₀ + 3 ^ (n + 1)) =
            truncKirchhoffWeight c s A (n + 1) y₀ := by
          rw [← truncKirchhoffWeight_mod_eq c s A (by omega), Nat.add_mod_right,
            truncKirchhoffWeight_mod_eq c s A (by omega)]
        have hm2 : truncKirchhoffWeight c s A (n + 1) (y₀ + 2 * 3 ^ (n + 1)) =
            truncKirchhoffWeight c s A (n + 1) y₀ := by
          rw [← truncKirchhoffWeight_mod_eq c s A (by omega), Nat.add_mul_mod_self_right,
            truncKirchhoffWeight_mod_eq c s A (by omega)]
        rw [hm1, hm2]; ring
      have hcard : ((coprimeClasses (n + 2)).card : ℝ) = 3 * ((coprimeClasses (n + 1)).card : ℝ) := by
        rw [coprimeClasses_card (by omega : 1 ≤ n + 2), coprimeClasses_card (by omega : 1 ≤ n + 1)]
        simp only [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega]
        push_cast; rw [pow_succ']; ring
      have hne : ((coprimeClasses (n + 1)).card : ℝ) ≠ 0 := by
        rw [coprimeClasses_card (by omega : 1 ≤ n + 1)]; positivity
      have hstep : coprimeMean (n + 2) (fun y => (truncKirchhoffWeight c s A (n + 2) y) ^ 2) =
          coprimeMean (n + 1) (fun y => (truncKirchhoffWeight c s A (n + 1) y) ^ 2) +
            coprimeMean (n + 2) (fun y => (truncTopTritFluc c s A (n + 2) y) ^ 2) := by
        unfold coprimeMean
        simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero, hlift]
        rw [hcard]; field_simp [hne]
      rw [hstep, ih, show Finset.Icc 2 (n + 2) = insert (n + 2) (Finset.Icc 2 (n + 1)) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]; ring

/-! ## 2. Pointwise Dominance by `#624` (`truncKirchhoffOp_le_full`) -/

/-- **Pointwise Dominance (`K_r^{(c, A)}(s) f ≤ K_r^{(c)}(s) f` for all `f ≥ 0`).** -/
theorem truncKirchhoffOp_le_full {c : ℤ} {s : ℝ} {A r : ℕ} (hs : 0 < s)
    {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) (y : ℕ) :
    truncKirchhoffOp c s A r f y ≤ kirchhoffOpParam c s r f y := by
  let P : ℕ := 2 * 3 ^ r
  have hP : 1 ≤ P := Nat.mul_pos (by decide) (pow_pos (by decide) r)
  let Q : ℤ := (3 : ℤ) ^ r
  let ym : ℤ := ((y % 3 ^ r : ℕ) : ℤ)
  unfold truncKirchhoffOp kirchhoffOpParam; dsimp only
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by norm_num)
  let g : ℕ → ℝ := fun a =>
    let num : ℤ := (2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c
    if num % 3 = 0 ∧ intModThreePow r (num / 3) % 3 ≠ 0 then f (intModThreePow r (num / 3)) else 0
  have hg_per : ∀ a : ℕ, g (a + P) = g a := fun a => by
    have h2P : ((2 : ℤ) ^ P) % (3 * Q) = 1 := by
      have h1 : (2 : ℤ) ^ P % (3 : ℤ) ^ (r + 1) = 1 := by
        have h := two_pow_period_mod_three_pow (by omega : 1 ≤ r + 1)
        have hpe : 2 * 3 ^ r = 2 * 3 ^ (r + 1 - 1) := by simp
        exact_mod_cast (by rw [← hpe] at h; exact h : (2 : ℕ) ^ P % 3 ^ (r + 1) = 1)
      have h3Q : 3 * Q = (3 : ℤ) ^ (r + 1) := by dsimp [Q]; rw [pow_succ']
      rw [h3Q]; exact h1
    set k : ℤ := ((2 : ℤ) ^ P) / (3 * Q)
    have h2P_eq : (2 : ℤ) ^ P = 1 + k * (3 * Q) := by
      have hdm := Int.mul_ediv_add_emod ((2 : ℤ) ^ P) (3 * Q); rw [h2P] at hdm; dsimp [k]; linarith
    have hnum_eq : (2 : ℤ) ^ (a + P) * (ym + (j : ℤ) * Q) - c =
        ((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) + 3 * (k * (2 : ℤ) ^ a * (ym + (j : ℤ) * Q) * Q) := by
      rw [pow_add, h2P_eq]; ring
    dsimp [g]; rw [hnum_eq]
    have hmod : (((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) + 3 * (k * (2 : ℤ) ^ a * (ym + (j : ℤ) * Q) * Q)) % 3 =
        ((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) % 3 := by
      rw [Int.add_emod, Int.mul_emod (3 : ℤ), show (3 : ℤ) % 3 = 0 by decide, zero_mul, Int.zero_emod, add_zero, Int.emod_emod]
    have hdiv : (((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) + 3 * (k * (2 : ℤ) ^ a * (ym + (j : ℤ) * Q) * Q)) / 3 =
        ((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) / 3 + (k * (2 : ℤ) ^ a * (ym + (j : ℤ) * Q)) * Q := by
      rw [Int.add_mul_ediv_left _ _ (by decide : (3 : ℤ) ≠ 0)]
    have hred : intModThreePow r
        (((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) / 3 + (k * (2 : ℤ) ^ a * (ym + (j : ℤ) * Q)) * Q) =
        intModThreePow r (((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) / 3) := by
      unfold intModThreePow; dsimp [Q]; rw [Int.add_mul_emod_self_right]
    rw [hmod, hdiv, hred]
  have hwt_l : ∀ a : ℕ, (if ((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) % 3 = 0 ∧
      intModThreePow r (((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) / 3) % 3 ≠ 0
      then truncStepWeight s a * f (intModThreePow r (((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) / 3))
      else 0) = truncStepWeight s a * g a := fun _ => by dsimp [g]; split_ifs <;> ring
  have hwt_r : ∀ a : ℕ, (if ((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) % 3 = 0 ∧
      intModThreePow r (((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) / 3) % 3 ≠ 0
      then kirchhoffStepWeight s P a * f (intModThreePow r (((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) / 3))
      else 0) = kirchhoffStepWeight s P a * g a := fun _ => by dsimp [g]; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun a _ => hwt_l a, Finset.sum_congr rfl fun a _ => hwt_r a]
  let K : ℕ := A / P + 1
  have hsub : Finset.Icc 1 A ⊆ Finset.Icc 1 (K * P) :=
    Finset.Icc_subset_Icc_right (by
      have hdm := Nat.div_add_mod A P; have hlt := Nat.mod_lt A hP; dsimp [K]; nlinarith)
  have hg_nn : ∀ a : ℕ, 0 ≤ g a := fun a => by dsimp [g]; split_ifs; exact hf _; exact le_rfl
  have hle1 : ∑ a ∈ Finset.Icc 1 A, truncStepWeight s a * g a ≤
      ∑ a ∈ Finset.Icc 1 (K * P), truncStepWeight s a * g a :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ =>
      mul_nonneg (truncStepWeight_pos s a).le (hg_nn a)
  have hblock : ∑ a ∈ Finset.Icc 1 (K * P), truncStepWeight s a * g a =
      ∑ a₀ ∈ Finset.Icc 1 P,
        (∑ m ∈ Finset.range K, (2 : ℝ) ^ (-(s * (P : ℝ) * (m : ℝ)))) *
          ((3 : ℝ) ^ s * (2 : ℝ) ^ (-(s * (a₀ : ℝ))) * g a₀) := by
    have hbi : Finset.Icc 1 (K * P) =
        (Finset.Icc 1 P).biUnion (fun a₀ => (Finset.range K).image (fun m => a₀ + m * P)) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨ha1, haK⟩
        refine ⟨(a - 1) % P + 1, ⟨by omega, by have := Nat.mod_lt (a - 1) hP; omega⟩,
          (a - 1) / P, ?_, ?_⟩
        · exact (Nat.div_lt_iff_lt_mul hP).mpr (by omega)
        · have hdm := Nat.div_add_mod (a - 1) P; rw [mul_comm] at hdm; omega
      · rintro ⟨a₀, ⟨h1, h2⟩, m, hm, rfl⟩; exact ⟨by omega, by nlinarith⟩
    rw [hbi, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun a₀ _ => ?_
      rw [Finset.sum_image (fun m₁ _ m₂ _ h => Nat.eq_of_mul_eq_mul_right hP (by omega)), Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hg_m : ∀ k : ℕ, g (a₀ + k * P) = g a₀ := fun k => by
        induction k with
        | zero => simp
        | succ k ih => rw [show a₀ + (k + 1) * P = (a₀ + k * P) + P by ring, hg_per, ih]
      rw [hg_m m]; unfold truncStepWeight
      have hpow : (2 : ℝ) ^ (-(s * ((a₀ + m * P : ℕ) : ℝ))) =
          (2 : ℝ) ^ (-(s * (P : ℝ) * (m : ℝ))) * (2 : ℝ) ^ (-(s * (a₀ : ℝ))) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; push_cast; ring
      rw [hpow]; ring
    · intro a₁ ha₁ a₂ ha₂ hne
      rw [Function.onFun, Finset.disjoint_left]; intro x hx₁ hx₂
      simp only [Finset.mem_image, Finset.mem_range] at hx₁ hx₂
      rcases hx₁ with ⟨m₁, _, rfl⟩; rcases hx₂ with ⟨m₂, _, heq⟩
      rw [Finset.mem_coe, Finset.mem_Icc] at ha₁ ha₂
      have hm : (a₁ - 1) % P = (a₂ - 1) % P := by
        have h1 : (a₁ + m₁ * P - 1) % P = (a₁ - 1) % P := by
          rw [show a₁ + m₁ * P - 1 = (a₁ - 1) + m₁ * P by omega, Nat.add_mul_mod_self_right]
        have h2 : (a₂ + m₂ * P - 1) % P = (a₂ - 1) % P := by
          rw [show a₂ + m₂ * P - 1 = (a₂ - 1) + m₂ * P by omega, Nat.add_mul_mod_self_right]
        rw [← h1, ← h2, heq]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
      exact hne (by omega)
  have hgeom_le : ∑ m ∈ Finset.range K, (2 : ℝ) ^ (-(s * (P : ℝ) * (m : ℝ))) ≤
      (2 : ℝ) ^ (s * (P : ℝ)) / ((2 : ℝ) ^ (s * (P : ℝ)) - 1) := by
    set q : ℝ := (2 : ℝ) ^ (-(s * (P : ℝ)))
    have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
    have hq_lt1 : q < 1 := by
      dsimp [q]; rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact (inv_lt_one₀ (Real.rpow_pos_of_pos (by norm_num) _)).mpr
        (two_rpow_gt_one (mul_pos hs (by exact_mod_cast hP)))
    have hrew : ∀ m : ℕ, (2 : ℝ) ^ (-(s * (P : ℝ) * (m : ℝ))) = q ^ m := fun m => by
      dsimp [q]; rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(s * (P : ℝ)))) m,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
    simp_rw [hrew]; rw [geom_sum_eq hq_lt1.ne]
    have h1 : (q ^ K - 1) / (q - 1) ≤ 1 / (1 - q) := by
      rw [show (q ^ K - 1) / (q - 1) = (1 - q ^ K) / (1 - q) by
        field_simp [show q - 1 ≠ 0 by linarith, show 1 - q ≠ 0 by linarith]; ring]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_pos.le K]) (by linarith)
    have h2 : 1 / (1 - q) = (2 : ℝ) ^ (s * (P : ℝ)) / ((2 : ℝ) ^ (s * (P : ℝ)) - 1) := by
      have h2p : (2 : ℝ) ^ (s * (P : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have h2m : (2 : ℝ) ^ (s * (P : ℝ)) - 1 ≠ 0 :=
        (sub_pos.mpr (two_rpow_gt_one (mul_pos hs (by exact_mod_cast hP)))).ne'
      rw [show q = ((2 : ℝ) ^ (s * (P : ℝ)))⁻¹ from Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) _]
      field_simp [h2p, h2m]
    exact h1.trans_eq h2
  calc ∑ a ∈ Finset.Icc 1 A, truncStepWeight s a * g a
      ≤ ∑ a₀ ∈ Finset.Icc 1 P,
          (∑ m ∈ Finset.range K, (2 : ℝ) ^ (-(s * (P : ℝ) * (m : ℝ)))) *
            ((3 : ℝ) ^ s * (2 : ℝ) ^ (-(s * (a₀ : ℝ))) * g a₀) := hle1.trans_eq hblock
    _ ≤ ∑ a₀ ∈ Finset.Icc 1 P, kirchhoffStepWeight s P a₀ * g a₀ := by
        refine Finset.sum_le_sum fun a₀ ha₀ => ?_
        have hle_a0 : a₀ ≤ P := (Finset.mem_Icc.mp ha₀).2
        have heq_w : (2 : ℝ) ^ (s * (P : ℝ)) / ((2 : ℝ) ^ (s * (P : ℝ)) - 1) *
            ((3 : ℝ) ^ s * (2 : ℝ) ^ (-(s * (a₀ : ℝ)))) = kirchhoffStepWeight s P a₀ := by
          unfold kirchhoffStepWeight
          have hsub_eq : (2 : ℝ) ^ (s * (P : ℝ)) * (2 : ℝ) ^ (-(s * (a₀ : ℝ))) =
              (2 : ℝ) ^ (s * ((P - a₀ : ℕ) : ℝ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Nat.cast_sub hle_a0]; ring_nf
          calc (2 : ℝ) ^ (s * (P : ℝ)) / ((2 : ℝ) ^ (s * (P : ℝ)) - 1) *
                ((3 : ℝ) ^ s * (2 : ℝ) ^ (-(s * (a₀ : ℝ))))
              = (3 : ℝ) ^ s * ((2 : ℝ) ^ (s * (P : ℝ)) * (2 : ℝ) ^ (-(s * (a₀ : ℝ)))) /
                  ((2 : ℝ) ^ (s * (P : ℝ)) - 1) := by ring
            _ = (3 : ℝ) ^ s * (2 : ℝ) ^ (s * ((P - a₀ : ℕ) : ℝ)) /
                  ((2 : ℝ) ^ (s * (P : ℝ)) - 1) := by rw [hsub_eq]
        rw [← heq_w, mul_assoc ((2 : ℝ) ^ (s * (P : ℝ)) / ((2 : ℝ) ^ (s * (P : ℝ)) - 1))]
        exact mul_le_mul_of_nonneg_right hgeom_le
          (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) s).le
            (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(s * (a₀ : ℝ)))).le) (hg_nn a₀))

/-! ## 3. Sharp W1-B Subshift Backward-Volume Obstruction Dichotomy (`A ≤ 3` vs. `A ≥ 4`) -/

private lemma geom_mean_lt_arith_mean2_w {w₁ w₂ x y : ℝ}
    (hw1 : 0 < w₁) (hw2 : 0 < w₂) (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) (hw : w₁ + w₂ = 1) :
    x ^ w₁ * y ^ w₂ < w₁ * x + w₂ * y := by
  have hlog : Real.log x ≠ Real.log y := fun h => hxy (Real.log_injOn_pos hx hy h)
  have hsc := strictConvexOn_exp.2 (Set.mem_univ (Real.log x)) (Set.mem_univ (Real.log y))
    hlog hw1 hw2 hw
  simp only [smul_eq_mul, Real.exp_log hx, Real.exp_log hy] at hsc
  calc x ^ w₁ * y ^ w₂
      = Real.exp (w₁ * Real.log x + w₂ * Real.log y) := by
          rw [Real.exp_add, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy,
            mul_comm (Real.log x) w₁, mul_comm (Real.log y) w₂]
    _ < w₁ * x + w₂ * y := hsc

private lemma rpow_lt_linear_of_Ioo {x s : ℝ} (hx : 0 < x) (hx1 : x ≠ 1)
    (hs0 : 0 < s) (hs1 : s < 1) : x ^ s < s * x + (1 - s) := by
  simpa using geom_mean_lt_arith_mean2_w hs0 (sub_pos.mpr hs1) hx
    (by norm_num : (0 : ℝ) < 1) hx1 (by ring)

private lemma three_div_two_pow_ne_one (a : ℕ) : (3 : ℝ) / (2 : ℝ) ^ a ≠ 1 := by
  intro h1
  have hpow : (2 : ℕ) ^ a = 3 := by
    have : (2 : ℝ) ^ a = 3 := by field_simp [show (2 : ℝ) ^ a ≠ 0 by positivity] at h1; linarith
    exact_mod_cast this
  cases a with
  | zero => norm_num at hpow
  | succ n => have := congr_arg (· % 2) hpow; simp [pow_succ] at this

private lemma truncEigFn_strict_convex_on_step {A : ℕ} (hA : 1 ≤ A) {s₁ s₂ : ℝ}
    (hs1 : 0 < s₁) (h12 : s₁ < s₂) (hs2 : s₂ ≤ 1)
    (hle : truncEigFn A s₁ ≤ 1) : truncEigFn A s₂ < 1 := by
  have hA1 : truncEigFn A 1 < 1 := by
    rw [← truncKirchhoffEigenval_eq_truncEigFn A (by norm_num : (0 : ℝ) < 1),
      truncKirchhoffEigenval_at_one]
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(A : ℝ))]
  rcases eq_or_lt_of_le hs2 with rfl | hs2_lt
  · exact hA1
  · set t : ℝ := (s₂ - s₁) / (1 - s₁)
    have ht0 : 0 < t := div_pos (by linarith) (by linarith)
    have ht1 : 0 < 1 - t := by
      have : t < 1 := (div_lt_one (by linarith)).mpr (by linarith); linarith
    have hs_eq : s₂ = (1 - t) * s₁ + t * 1 := by
      dsimp [t]; field_simp [show 1 - s₁ ≠ 0 by linarith]; ring
    have hterm : ∀ a ∈ Finset.Icc 1 A,
        ((3 : ℝ) / (2 : ℝ) ^ a) ^ s₂ <
          (1 - t) * ((3 : ℝ) / (2 : ℝ) ^ a) ^ s₁ + t * ((3 : ℝ) / (2 : ℝ) ^ a) ^ (1 : ℝ) := by
      intro a _
      set x : ℝ := (3 : ℝ) / (2 : ℝ) ^ a
      have hx_pos : 0 < x := div_pos (by norm_num) (by positivity)
      have hx_ne : x ^ s₁ ≠ x ^ (1 : ℝ) := fun heq => by
        have hlog : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hx_pos (three_div_two_pow_ne_one a)
        have h1 : s₁ = 1 := mul_right_cancel₀ hlog (by
          have := congr_arg Real.log heq
          rwa [Real.log_rpow hx_pos, Real.log_rpow hx_pos] at this)
        linarith
      have hgm := geom_mean_lt_arith_mean2_w ht1 ht0
        (Real.rpow_pos_of_pos hx_pos s₁) (Real.rpow_pos_of_pos hx_pos 1) hx_ne (by ring)
      calc x ^ s₂ = x ^ ((1 - t) * s₁ + t * 1) := by rw [hs_eq]
        _ = (x ^ s₁) ^ (1 - t) * (x ^ (1 : ℝ)) ^ t := by
            rw [Real.rpow_add hx_pos, mul_comm (1 - t) s₁, mul_comm t (1 : ℝ),
              Real.rpow_mul hx_pos.le, Real.rpow_mul hx_pos.le]
        _ < (1 - t) * x ^ s₁ + t * x ^ (1 : ℝ) := hgm
    have hsum := Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hA⟩⟩ hterm
    unfold truncEigFn at hle hA1 ⊢
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum; nlinarith

/-- **Subcritical Obstruction for `A ∈ {1, 2, 3}` (`0`-free, `00`-free, `000`-free).** -/
theorem truncKirchhoffEigenval_subcritical_le_three {A : ℕ}
    (hA : A ∈ ({1, 2, 3} : Finset ℕ)) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    truncKirchhoffEigenval A s < 1 := by
  have hmem : A = 1 ∨ A = 2 ∨ A = 3 := by simpa using hA
  have hA1 : 1 ≤ A := by rcases hmem with rfl | rfl | rfl <;> decide
  rcases eq_or_lt_of_le hs1 with rfl | hs_lt
  · rw [truncKirchhoffEigenval_at_one]
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(A : ℝ))]
  · rw [truncKirchhoffEigenval_eq_truncEigFn A hs0]; unfold truncEigFn
    have hle_sum : ∑ a ∈ Finset.Icc 1 A, ((3 : ℝ) / (2 : ℝ) ^ a) ^ s <
        ∑ a ∈ Finset.Icc 1 A, (s * ((3 : ℝ) / (2 : ℝ) ^ a) + (1 - s)) :=
      Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hA1⟩⟩ fun a _ =>
        rpow_lt_linear_of_Ioo (div_pos (by norm_num) (by positivity))
          (three_div_two_pow_ne_one a) hs0 hs_lt
    rcases hmem with rfl | rfl | rfl
    · simp only [show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton] at hle_sum ⊢; linarith
    · simp only [show Finset.Icc 1 2 = {1, 2} by decide,
        Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton] at hle_sum ⊢; linarith
    · simp only [show Finset.Icc 1 3 = {1, 2, 3} by decide,
        Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
        Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton] at hle_sum ⊢; linarith

/-- **Exact Unique Supercritical Threshold `s_*(A) ∈ (0, 1)` for Every `A ≥ 4`.** -/
theorem truncKirchhoffEigenval_unique_root_ge_four {A : ℕ} (hA : 4 ≤ A) :
    ∃! sStar : ℝ, sStar ∈ Set.Ioo (0 : ℝ) 1 ∧ truncKirchhoffEigenval A sStar = 1 ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) sStar, 1 < truncKirchhoffEigenval A s) ∧
      (∀ s ∈ Set.Ioc sStar 1, truncKirchhoffEigenval A s < 1) := by
  have hg0 : 1 < truncEigFn A 0 := by
    unfold truncEigFn; simp only [Real.rpow_zero, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    have : (4 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    linarith
  have hg1 : truncEigFn A 1 < 1 := by
    rw [← truncKirchhoffEigenval_eq_truncEigFn A (by norm_num : (0 : ℝ) < 1),
      truncKirchhoffEigenval_at_one]
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(A : ℝ))]
  have hcont_sum : Continuous (fun s : ℝ => ∑ a ∈ Finset.Icc 1 A, ((3 : ℝ) / (2 : ℝ) ^ a) ^ s) := by
    induction (Finset.Icc 1 A) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a S ha ih =>
        have hstep : (fun s : ℝ => ∑ b ∈ insert a S, ((3 : ℝ) / (2 : ℝ) ^ b) ^ s) =
            fun s : ℝ => ((3 : ℝ) / (2 : ℝ) ^ a) ^ s + ∑ b ∈ S, ((3 : ℝ) / (2 : ℝ) ^ b) ^ s :=
          funext fun _ => Finset.sum_insert ha
        rw [hstep]
        exact (Real.continuous_const_rpow (div_pos (by norm_num) (by positivity)).ne').add ih
  have hcont : ContinuousOn (truncEigFn A) (Set.Icc 0 1) :=
    (continuous_const.mul hcont_sum).continuousOn
  obtain ⟨s₀, hs0_mem, hs0_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont
    ⟨hg1.le, hg0.le⟩
  have hs0_pos : 0 < s₀ := lt_of_le_of_ne hs0_mem.1 (fun h => by subst h; linarith)
  have hs0_lt1 : s₀ < 1 := lt_of_le_of_ne hs0_mem.2 (fun h => by subst h; linarith)
  have hgt_left : ∀ s ∈ Set.Ioo (0 : ℝ) s₀, 1 < truncEigFn A s := fun s hs => by
    by_contra hle; push Not at hle
    linarith [truncEigFn_strict_convex_on_step (by omega) hs.1 hs.2 hs0_lt1.le hle]
  have hlt_right : ∀ s ∈ Set.Ioc s₀ 1, truncEigFn A s < 1 := fun s hs =>
    truncEigFn_strict_convex_on_step (by omega) hs0_pos hs.1 hs.2 hs0_eq.le
  refine ⟨s₀, ⟨⟨hs0_pos, hs0_lt1⟩, (truncKirchhoffEigenval_eq_truncEigFn A hs0_pos).trans hs0_eq,
      fun s hs => (truncKirchhoffEigenval_eq_truncEigFn A hs.1).symm ▸ hgt_left s hs,
      fun s hs => (truncKirchhoffEigenval_eq_truncEigFn A (lt_trans hs0_pos hs.1)).symm ▸ hlt_right s hs⟩,
    fun s' ⟨hs'_mem, hs'_eq, _, _⟩ => ?_⟩
  have hg_s' : truncEigFn A s' = 1 := (truncKirchhoffEigenval_eq_truncEigFn A hs'_mem.1).symm.trans hs'_eq
  rcases lt_trichotomy s' s₀ with hlt | rfl | hgt
  · linarith [hgt_left s' ⟨hs'_mem.1, hlt⟩]
  · rfl
  · linarith [hlt_right s' ⟨hgt, hs'_mem.2.le⟩]

/-- **Explicit Bracket `3 / 5 < s_*(4) < 2 / 3` for `0000`-Free (`A = 4`, numerical `0.645543`).** -/
theorem truncKirchhoffEigenval_four_bracket :
    1 < truncKirchhoffEigenval 4 (3 / 5) ∧ truncKirchhoffEigenval 4 (2 / 3) < 1 := by
  have hrpow_gt : ∀ {a b : ℝ} {n : ℕ}, 0 < a → 0 ≤ b → n ≠ 0 → b ^ n < a → b < a ^ (1 / (n : ℝ)) :=
    fun {a b n} ha hb hn h => by
      by_contra hle; push Not at hle
      have : (a ^ (1 / (n : ℝ))) ^ n ≤ b ^ n := pow_le_pow_left₀ (Real.rpow_nonneg ha.le _) hle n
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, one_div_mul_cancel (by exact_mod_cast hn), Real.rpow_one] at this
      linarith
  have hrpow_lt : ∀ {a b : ℝ} {n : ℕ}, 0 < a → 0 ≤ b → n ≠ 0 → a < b ^ n → a ^ (1 / (n : ℝ)) < b :=
    fun {a b n} ha hb hn h => by
      by_contra hle; push Not at hle
      have hpw : b ^ n ≤ (a ^ (1 / (n : ℝ))) ^ n := pow_le_pow_left₀ hb hle n
      rw [← Real.rpow_natCast (a ^ (1 / (n : ℝ))) n, ← Real.rpow_mul ha.le,
        one_div_mul_cancel (by exact_mod_cast hn), Real.rpow_one] at hpw
      linarith
  constructor
  · unfold truncKirchhoffEigenval
    have hden : 0 < (2 : ℝ) ^ (3 / 5 : ℝ) - 1 := sub_pos.mpr (two_rpow_gt_one (by norm_num))
    rw [one_lt_div hden]
    have h2 : (2 : ℝ) ^ (3 / 5 : ℝ) < 1516 / 1000 := by
      have h1 := hrpow_lt (a := 8) (b := 1516 / 1000) (n := 5) (by norm_num) (by norm_num) (by decide) (by norm_num)
      have h2p : (2 : ℝ) ^ (3 / 5 : ℝ) = (8 : ℝ) ^ (1 / ((5 : ℕ) : ℝ)) := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      rwa [← h2p] at h1
    have h3 : (1000 / 1552 : ℝ) < (3 : ℝ) ^ (3 / 5 - 1 : ℝ) := by
      have h1 := hrpow_lt (a := 9) (b := 1552 / 1000) (n := 5) (by norm_num) (by norm_num) (by decide) (by norm_num)
      have h3p : (3 : ℝ) ^ (2 / 5 : ℝ) = (9 : ℝ) ^ (1 / ((5 : ℕ) : ℝ)) := by
        rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      rw [← h3p] at h1
      rw [show (3 / 5 - 1 : ℝ) = -(2 / 5 : ℝ) by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
      simpa [inv_div] using inv_strictAnti₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (2 / 5 : ℝ)) h1
    have h4 : (2 : ℝ) ^ (-(3 / 5 * (4 : ℝ))) < 1000 / 5278 := by
      have h1 := hrpow_gt (a := 4096) (b := 5278 / 1000) (n := 5) (by norm_num) (by norm_num) (by decide) (by norm_num)
      have h2p : (2 : ℝ) ^ (12 / 5 : ℝ) = (4096 : ℝ) ^ (1 / ((5 : ℕ) : ℝ)) := by
        rw [show (4096 : ℝ) = (2 : ℝ) ^ (12 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      rw [← h2p] at h1
      rw [show (-(3 / 5 * (4 : ℝ))) = -(12 / 5 : ℝ) by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      simpa [inv_div] using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 5278 / 1000) h1
    have h3p : 0 ≤ (3 : ℝ) ^ (3 / 5 - 1 : ℝ) := Real.rpow_nonneg (by norm_num) _
    nlinarith
  · unfold truncKirchhoffEigenval
    have hden : 0 < (2 : ℝ) ^ (2 / 3 : ℝ) - 1 := sub_pos.mpr (two_rpow_gt_one (by norm_num))
    rw [div_lt_one hden]
    have h2 : (1587 / 1000 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) := by
      have h1 := hrpow_gt (a := 4) (b := 1587 / 1000) (n := 3) (by norm_num) (by norm_num) (by decide) (by norm_num)
      have h2p : (2 : ℝ) ^ (2 / 3 : ℝ) = (4 : ℝ) ^ (1 / ((3 : ℕ) : ℝ)) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      rwa [← h2p] at h1
    have h3 : (3 : ℝ) ^ (2 / 3 - 1 : ℝ) < 1000 / 1442 := by
      have h1 := hrpow_gt (a := 3) (b := 1442 / 1000) (n := 3) (by norm_num) (by norm_num) (by decide) (by norm_num)
      rw [show (2 / 3 - 1 : ℝ) = -(1 / 3 : ℝ) by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
      simpa [inv_div] using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1442 / 1000) h1
    have h4 : (1000 / 6350 : ℝ) < (2 : ℝ) ^ (-(2 / 3 * (4 : ℝ))) := by
      have h1 := hrpow_lt (a := 256) (b := 6350 / 1000) (n := 3) (by norm_num) (by norm_num) (by decide) (by norm_num)
      have h2p : (2 : ℝ) ^ (8 / 3 : ℝ) = (256 : ℝ) ^ (1 / ((3 : ℕ) : ℝ)) := by
        rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      rw [← h2p] at h1
      rw [show (-(2 / 3 * (4 : ℝ))) = -(8 / 3 : ℝ) by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      simpa [inv_div] using inv_strictAnti₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (8 / 3 : ℝ)) h1
    have h3p : 0 ≤ (3 : ℝ) ^ (2 / 3 - 1 : ℝ) := Real.rpow_nonneg (by norm_num) _
    nlinarith

/-- **Asymptotic Approach `s_*(A) → 1` as `A → ∞`.** -/
theorem truncKirchhoffEigenval_root_tendsto_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ A₀ : ℕ, 4 ≤ A₀ ∧ ∀ A : ℕ, A₀ ≤ A → ∀ sStar ∈ Set.Ioo (0 : ℝ) 1,
      truncKirchhoffEigenval A sStar = 1 → 1 - ε < sStar := by
  have hs0 : 0 < 1 - ε := by linarith
  have hs1 : 1 - ε < 1 := by linarith
  have hgt : 1 < kirchhoffEigenval (1 - ε) := by
    simpa [kirchhoffEigenval, primeKirchhoffEigenval] using
      prime_critical_slope_dichotomy.1.2.1 (1 - ε) hs0 hs1
  have hev : ∀ᶠ A : ℕ in atTop, 1 < truncKirchhoffEigenval A (1 - ε) :=
    (tendsto_truncKirchhoffEigenval hs0).eventually (Ioi_mem_nhds hgt)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨A₁, hA1⟩ := hev
  refine ⟨max 4 A₁, le_max_left _ _, fun A hA sStar hs_mem hs_eq => ?_⟩
  have h1_lt : 1 < truncKirchhoffEigenval A (1 - ε) := hA1 A (le_trans (le_max_right _ _) hA)
  obtain ⟨s₀, ⟨_, hs0_eq, hleft, hright⟩, _⟩ :=
    truncKirchhoffEigenval_unique_root_ge_four (le_trans (le_max_left _ _) hA)
  have hs_eq_s0 : sStar = s₀ := by
    rcases lt_trichotomy sStar s₀ with hlt | heq | hgt
    · linarith [hleft sStar ⟨hs_mem.1, hlt⟩]
    · exact heq
    · linarith [hright sStar ⟨hgt, hs_mem.2.le⟩]
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · linarith [heq ▸ hs_eq]
  · linarith [hright (1 - ε) ⟨hs_eq_s0 ▸ hlt, hs1.le⟩]

/-! ## 4. Principal Declaration `#626` (`0` Axioms, Honest Non-Closure) -/

/-- **Principal `#626` Bundle (`0` Axioms, `Side A` / `Side B`):**
Universal all-`A ≥ 1`, all-`r ≥ 1`, all-`s > 0`, all-`3 ∤ c` truncated `0^A`-free `3`-adic
Kirchhoff operator theory (`W3-C` + `W1-B`), explicit `collatz_conjecture_closed = false`. -/
theorem truncated_subshift_kirchhoff_nilpotency_and_volume_obstruction_core :
    (∀ (A : ℕ) (s : ℝ), 0 < s →
      truncKirchhoffEigenval A s = (1 / 3 : ℝ) * ∑ a ∈ Finset.Icc 1 A, truncStepWeight s a ∧
      truncKirchhoffEigenval A 1 = 1 - (2 : ℝ) ^ (-(A : ℝ)) ∧
      truncKirchhoffEigenval A s < kirchhoffEigenval s) ∧
    (∀ s : ℝ, 0 < s → Tendsto (fun A : ℕ => truncKirchhoffEigenval A s) atTop (nhds (kirchhoffEigenval s))) ∧
    (∀ (c : ℤ) (s : ℝ) (A r : ℕ), 1 ≤ A → 0 < s → 1 ≤ r → c % 3 ≠ 0 → ∀ (f : ℕ → ℝ) (y : ℕ),
      ((truncKirchhoffOp c s A r)^[r] f) y =
        (truncKirchhoffEigenval A s) ^ r * truncKirchhoffWeight c s A r y * coprimeMean r f ∧
      truncKirchhoffOp c s A r (truncKirchhoffWeight c s A r) y =
        truncKirchhoffEigenval A s * truncKirchhoffWeight c s A r y ∧
      truncKirchhoffWeight c s A r (mulModThreePow c r y) = truncKirchhoffWeight 1 s A r y) ∧
    (∀ (c : ℤ) (s : ℝ) (A r : ℕ), 1 ≤ A → 0 < s → 1 ≤ r → c % 3 ≠ 0 →
      coprimeMean r (truncKirchhoffWeight c s A r) = 1 ∧
      coprimeMean r (fun y => (truncKirchhoffWeight c s A r y) ^ 2) =
        coprimeMean 1 (fun y => (truncKirchhoffWeight c s A 1 y) ^ 2) +
          ∑ j ∈ Finset.Icc 2 r, coprimeMean j (fun y => (truncTopTritFluc c s A j y) ^ 2)) ∧
    (∀ (c : ℤ) (s : ℝ) (A r : ℕ), 0 < s → ∀ (f : ℕ → ℝ), (∀ x, 0 ≤ f x) → ∀ y : ℕ,
      truncKirchhoffOp c s A r f y ≤ kirchhoffOpParam c s r f y) ∧
    ((∀ A ∈ ({1, 2, 3} : Finset ℕ), ∀ s : ℝ, 0 < s → s ≤ 1 → truncKirchhoffEigenval A s < 1) ∧
     (∀ A : ℕ, 4 ≤ A → ∃! sStar : ℝ, sStar ∈ Set.Ioo (0 : ℝ) 1 ∧ truncKirchhoffEigenval A sStar = 1 ∧
       (∀ s ∈ Set.Ioo (0 : ℝ) sStar, 1 < truncKirchhoffEigenval A s) ∧
       (∀ s ∈ Set.Ioc sStar 1, truncKirchhoffEigenval A s < 1)) ∧
     (1 < truncKirchhoffEigenval 4 (3 / 5) ∧ truncKirchhoffEigenval 4 (2 / 3) < 1) ∧
     (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ A₀ : ℕ, 4 ≤ A₀ ∧ ∀ A : ℕ, A₀ ≤ A →
       ∀ sStar ∈ Set.Ioo (0 : ℝ) 1, truncKirchhoffEigenval A sStar = 1 → 1 - ε < sStar)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun A _ hs => ⟨truncKirchhoffEigenval_eq_sum A hs, truncKirchhoffEigenval_at_one A,
      truncKirchhoffEigenval_lt_full A hs⟩,
   fun _ hs => tendsto_truncKirchhoffEigenval hs,
   fun _ _ _ _ hA hs hr hc f y => ⟨truncKirchhoffOp_iterate_r_eq_rank_one hA hs hc _ hr f y,
      truncKirchhoffWeight_fixed hA hs hr hc y,
      truncKirchhoffWeight_odd_c_conjugacy hr hc y⟩,
   fun _ _ _ _ hA hs hr hc => ⟨coprimeMean_truncKirchhoffWeight hA hs hr hc,
      truncKirchhoffWeight_l2_pythagoras hA hs hc hr⟩,
   fun _ _ _ _ hs _ hf y => truncKirchhoffOp_le_full hs hf y,
   ⟨fun _ hA _ hs0 hs1 => truncKirchhoffEigenval_subcritical_le_three hA hs0 hs1,
    fun _ hA => truncKirchhoffEigenval_unique_root_ge_four hA,
    truncKirchhoffEigenval_four_bracket,
    fun _ hε0 hε1 => truncKirchhoffEigenval_root_tendsto_one hε0 hε1⟩,
   ⟨false, rfl⟩⟩

end CollatzAnalytic.TruncatedSubshiftKirchhoffCore

-- APAF Bioinformatics | TruncatedSubshiftKirchhoffCore.lean | Approved | 2026-12-23
