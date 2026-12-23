/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ParametricKirchhoffOperatorBase
import CollatzAnalytic.TowerSyracIterDistEquivalenceAndLpMomentCore

/-!
# Parametric `3`-Adic Kirchhoff Operator: Rank-`1` Nilpotency, `#421` Transfer, & Kakutani Threshold (`#624`)

Completes Track A1 on top of `ParametricKirchhoffOperatorBase`, `KirchhoffOperatorNilpotencyCore`
(`#623`), and `TowerSyracIterDistEquivalenceAndLpMomentCore` (`#421`) unconditionally (`0` extra
axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides):

1. **`kirchhoffOpParam_iterate_r_eq_rank_one` & `kirchhoffOpParam_spectrum_eigenval_or_zero`:**
   For all `s > 0`, `r ≥ 1`, and `c : ℤ` with `3 ∤ c`, `(K_r^{(c)}(s))^[r]` has rank `1` with
   unique non-zero eigenvalue `λ_3(s) = 3^(s - 1) / (2^s - 1)`.
2. **`kirchhoffWeightParam_fibreAvg` & `kirchhoffWeightParam_l2_pythagoras`:**
   Exact martingale consistency and `L^2` Pythagoras orthogonality for all `s > 0`, `3 ∤ c`.
3. **`kirchhoffWeight_all_c_l2_poly_bound`, `kirchhoffWeight_all_c_lp_uniform_bound`, &
   `kirchhoffWeight_all_c_orlicz_llogl_uniform_bound`:**
   Transfers `#421`'s unconditional `L^2`, uniform subcritical `L^p` (`1 < p < 2`), and uniform
   Orlicz `L log L` bounds from `3x + 1` to every `3x + c` (`3 ∤ c`).
4. **`kirchhoffWeightParam_corner_geom_lower_all_c`, `corner_growth_factor_gt_one_iff`, &
   `kirchhoffWeightParam_unbounded_of_gt_log2_three_halves`:**
   Sharp Kakutani singularity corner threshold at `s_sing = log_2(3 / 2) ≈ 0.5849625`.
5. **Principal Declaration `#624`:**
   `parametric_kirchhoff_nilpotency_lp_odd_c_transfer_and_kakutani_threshold_core`.
-/

namespace CollatzAnalytic.ParametricKirchhoffPhaseTransitionCore

open scoped BigOperators
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.TwoPowOrderModThreePowLTEBase
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.ModThreePowMartingaleOrthogonalityAndSingularityCore
open CollatzAnalytic.KirchhoffOperatorNilpotencyBase
open CollatzAnalytic.KirchhoffOperatorNilpotencyCore
open CollatzAnalytic.ParametricKirchhoffOperatorBase
open CollatzAnalytic.TowerSyracIterDistEquivalenceAndLpMomentCore

/-! ## 1. `r = 1` Base Case, Recovery of `#623`, & All-`s` Rank-`1` Nilpotency -/

/-- Level-`r` parametric top-trit increment `Δh_r^{(c, s)}`. -/
noncomputable def paramTopTritFluc (c : ℤ) (s : ℝ) (r y : ℕ) : ℝ :=
  kirchhoffWeightParam c s r y - kirchhoffWeightParam c s (r - 1) y

/-- Critical Kakutani singularity exponent `s_sing = log_2(3 / 2)`. -/
noncomputable def sSingThreeHalves : ℝ :=
  Real.log (3 / 2) / Real.log 2

lemma kirchhoffWeightParam_at_one (c : ℤ) (r : ℕ) (y : ℕ) :
    kirchhoffWeightParam c 1 r y = kirchhoffWeight c r y := by
  unfold kirchhoffWeightParam kirchhoffWeight
  rw [kirchhoffEigenval_at_one, inv_one, one_pow, one_mul]
  have hiter : ∀ n : ℕ, ∀ f : ℕ → ℝ, ∀ z : ℕ,
      ((kirchhoffOpParam c 1 r)^[n] f) z = ((kirchhoffOp c r)^[n] f) z := fun n => by
    induction n with
    | zero => intro f z; rfl
    | succ m ih =>
        intro f z
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', kirchhoffOpParam_at_one]
        exact kirchhoffOp_congr_mod (fun x _ _ => ih f x) z
  exact hiter r (fun _ => 1) y

lemma kirchhoffWeightParam_nonneg {c : ℤ} {s : ℝ} {r : ℕ} (hs : 0 < s) (y : ℕ) :
    0 ≤ kirchhoffWeightParam c s r y := by
  unfold kirchhoffWeightParam
  refine mul_nonneg (pow_nonneg (inv_nonneg.mpr (kirchhoffEigenval_pos hs).le) _) ?_
  have hiter : ∀ n : ℕ, ∀ f : ℕ → ℝ, (∀ x, 0 ≤ f x) →
      ∀ z, 0 ≤ ((kirchhoffOpParam c s r)^[n] f) z := fun n => by
    induction n with
    | zero => intro f hf z; exact hf z
    | succ m ih =>
        intro f hf z
        rw [Function.iterate_succ_apply']
        exact kirchhoffOpParam_nonneg hs (ih f hf) z
  exact hiter r (fun _ => 1) (fun _ => by norm_num) y

lemma kirchhoffWeightParam_mod_eq (c : ℤ) (s : ℝ) {r : ℕ} (hr : 1 ≤ r) (y : ℕ) :
    kirchhoffWeightParam c s r (y % 3 ^ r) = kirchhoffWeightParam c s r y := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  unfold kirchhoffWeightParam
  rw [Function.iterate_succ_apply', kirchhoffOpParam_mod_eq]

lemma kirchhoffOpParam_one_pos_one_formula {s : ℝ} (hs : 0 < s) (f : ℕ → ℝ) (y : ℕ) :
    kirchhoffOpParam 1 s 1 f y =
      kirchhoffEigenval s *
        (match y % 3 with
         | 1 => 2 / (1 + (2 : ℝ) ^ s)
         | 2 => 2 * (2 : ℝ) ^ s / (1 + (2 : ℝ) ^ s)
         | _ => 0) * coprimeMean 1 f := by
  have hc1 : coprimeClasses 1 = {1, 2} := by decide
  have hmean : coprimeMean 1 f = (f 1 + f 2) / 2 := by
    unfold coprimeMean; rw [hc1, Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num
  have hrange3 : (Finset.range 3 : Finset ℕ) = {0, 1, 2} := by decide
  have hIcc6 : (Finset.Icc 1 6 : Finset ℕ) = {1, 2, 3, 4, 5, 6} := by decide
  set t : ℝ := (2 : ℝ) ^ s
  have ht_gt : (1 : ℝ) < t := two_rpow_gt_one hs
  have ht_pos : 0 < t := by linarith
  have h1t : 1 + t ≠ 0 := by linarith
  have htm1 : t - 1 ≠ 0 := by linarith
  have ht6 : t ^ 6 - 1 ≠ 0 := by
    have : (1 : ℝ) < t ^ 6 := one_lt_pow₀ ht_gt (by decide)
    linarith
  have hw_val : ∀ a : ℕ, a ≤ 6 →
      kirchhoffStepWeight s 6 a = (3 : ℝ) ^ s * t ^ (6 - a) / (t ^ 6 - 1) := fun a _ => by
    unfold kirchhoffStepWeight
    have hpow : ∀ m : ℕ, (2 : ℝ) ^ (s * (m : ℝ)) = t ^ m := fun m => by
      dsimp [t]; rw [← Real.rpow_natCast ((2 : ℝ) ^ s) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hpow (6 - a), hpow 6]
  have h3s : (3 : ℝ) ^ s = 3 * (3 : ℝ) ^ (s - 1) := by
    calc (3 : ℝ) ^ s = (3 : ℝ) ^ ((s - 1) + 1) := by ring_nf
      _ = (3 : ℝ) ^ (s - 1) * (3 : ℝ) ^ (1 : ℝ) := Real.rpow_add (by norm_num) _ _
      _ = 3 * (3 : ℝ) ^ (s - 1) := by rw [Real.rpow_one]; ring
  rw [hmean]
  unfold kirchhoffOpParam kirchhoffEigenval
  simp only [pow_one, show (2 * 3 : ℕ) = 6 by decide, hrange3, hIcc6,
    Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4, 5, 6} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5, 6} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5, 6} : Finset ℕ)),
    Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6} : Finset ℕ)),
    Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6} : Finset ℕ)),
    Finset.sum_singleton]
  have hy_cases : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  rcases hy_cases with h | h | h
  · simp [h, intModThreePow]
  · simp [h, intModThreePow, hw_val 2 (by decide), hw_val 4 (by decide), hw_val 6 (by decide)]
    rw [h3s, show (2 : ℝ) ^ s = t from rfl]; field_simp [h1t, htm1, ht6]; ring
  · simp [h, intModThreePow, hw_val 1 (by decide), hw_val 3 (by decide), hw_val 5 (by decide)]
    rw [h3s, show (2 : ℝ) ^ s = t from rfl]; field_simp [h1t, htm1, ht6]; ring

lemma kirchhoffWeightParam_one_pos_one {s : ℝ} (hs : 0 < s) (y : ℕ) :
    kirchhoffWeightParam 1 s 1 y =
      match y % 3 with
      | 1 => 2 / (1 + (2 : ℝ) ^ s)
      | 2 => 2 * (2 : ℝ) ^ s / (1 + (2 : ℝ) ^ s)
      | _ => 0 := by
  unfold kirchhoffWeightParam
  simp only [Function.iterate_one, pow_one]
  rw [kirchhoffOpParam_one_pos_one_formula hs]
  have hc1 : coprimeClasses 1 = {1, 2} := by decide
  have hmean1 : coprimeMean 1 (fun _ => (1 : ℝ)) = 1 := by simp [coprimeMean, hc1]
  have hne : kirchhoffEigenval s ≠ 0 := (kirchhoffEigenval_pos hs).ne'
  rw [hmean1, mul_one, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- **All-`s` Odd-`c` Weight Conjugacy (`∀ r ≥ 1, ∀ s : ℝ, ∀ c : ℤ, c % 3 ≠ 0`).** -/
theorem kirchhoffWeightParam_odd_c_conjugacy {c : ℤ} {s : ℝ} {r : ℕ}
    (hr : 1 ≤ r) (hc : c % 3 ≠ 0) (y : ℕ) :
    kirchhoffWeightParam c s r (mulModThreePow c r y) = kirchhoffWeightParam 1 s r y := by
  unfold kirchhoffWeightParam
  rw [kirchhoffOpParam_iterate_odd_c_conjugacy hr hc r (fun _ => 1) y]

private lemma coprimeMean_kirchhoffOpParam_one {c : ℤ} {s : ℝ}
    (hs : 0 < s) (hc : c % 3 ≠ 0) (f : ℕ → ℝ) :
    coprimeMean 1 (kirchhoffOpParam c s 1 f) = kirchhoffEigenval s * coprimeMean 1 f := by
  have hc1 : coprimeClasses 1 = {1, 2} := by decide
  have h1t : 1 + (2 : ℝ) ^ s ≠ 0 := by linarith [two_rpow_gt_one hs]
  have hmean_eq : coprimeMean 1 (fun x => kirchhoffOpParam c s 1 f (mulModThreePow c 1 x)) =
      coprimeMean 1 (kirchhoffOpParam 1 s 1 (fun z => f (mulModThreePow c 1 z))) := by
    unfold coprimeMean
    exact congrArg (fun t => t / ((coprimeClasses 1).card : ℝ))
      (Finset.sum_congr rfl fun x _ => kirchhoffOpParam_odd_c_conjugacy (by decide : 1 ≤ 1) hc f x)
  have hpos' : coprimeMean 1 (fun x => f (mulModThreePow c 1 x)) = coprimeMean 1 f :=
    coprimeMean_conj (by decide : 1 ≤ 1) hc f
  rw [← coprimeMean_conj (by decide : 1 ≤ 1) hc (kirchhoffOpParam c s 1 f), hmean_eq]
  change (∑ y ∈ coprimeClasses 1, kirchhoffOpParam 1 s 1 (fun z => f (mulModThreePow c 1 z)) y) /
      ((coprimeClasses 1).card : ℝ) = kirchhoffEigenval s * coprimeMean 1 f
  rw [hc1, Finset.sum_insert (by simp), Finset.sum_singleton,
    kirchhoffOpParam_one_pos_one_formula hs _ 1, kirchhoffOpParam_one_pos_one_formula hs _ 2]
  simp only [show 1 % 3 = 1 by decide, show 2 % 3 = 2 by decide, hpos']
  norm_num [hc1]; field_simp [h1t]

/-- **Scaled Mean Conservation (`∀ r ≥ 1, ∀ s > 0, ∀ c : ℤ, c % 3 ≠ 0`).** -/
theorem kirchhoffOpParam_preserves_coprimeMean_scaled {c : ℤ} {s : ℝ}
    (hs : 0 < s) (hc : c % 3 ≠ 0) :
    ∀ {r : ℕ}, 1 ≤ r → ∀ f : ℕ → ℝ,
      coprimeMean r (kirchhoffOpParam c s r f) = kirchhoffEigenval s * coprimeMean r f
  | 0, hr, _ => by omega
  | 1, _, f => coprimeMean_kirchhoffOpParam_one hs hc f
  | m + 2, _, f => by
      rw [← coprimeMean_fibreAvg (by omega : 1 ≤ m + 1) (kirchhoffOpParam c s (m + 2) f)]
      have hcomm : coprimeMean (m + 1) (fibreAvg (m + 2) (kirchhoffOpParam c s (m + 2) f)) =
          coprimeMean (m + 1) (kirchhoffOpParam c s (m + 1) (fibreAvg (m + 2) f)) := by
        unfold coprimeMean; congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        exact fibreAvg_kirchhoffOpParam_eq hs (by omega : 2 ≤ m + 2) f y
      rw [hcomm, kirchhoffOpParam_preserves_coprimeMean_scaled hs hc (by omega : 1 ≤ m + 1),
        coprimeMean_fibreAvg (by omega : 1 ≤ m + 1) f]

private lemma fibreAvg_iterate_kirchhoffOpParam {c : ℤ} {s : ℝ} {r : ℕ}
    (hs : 0 < s) (hr : 2 ≤ r) :
    ∀ n : ℕ, ∀ f : ℕ → ℝ, ∀ y : ℕ,
      fibreAvg r ((kirchhoffOpParam c s r)^[n] f) y =
        ((kirchhoffOpParam c s (r - 1))^[n] (fibreAvg r f)) y
  | 0, _, _ => rfl
  | n + 1, f, y => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        fibreAvg_kirchhoffOpParam_eq hs hr]
      have hcongr : fibreAvg r ((kirchhoffOpParam c s r)^[n] f) =
          (kirchhoffOpParam c s (r - 1))^[n] (fibreAvg r f) :=
        funext (fibreAvg_iterate_kirchhoffOpParam hs hr n f)
      rw [hcongr]

private lemma kirchhoffOpParam_iterate_r_const_aux {c : ℤ} {s : ℝ}
    (hs : 0 < s) (hc : c % 3 ≠ 0) :
    ∀ r : ℕ, 1 ≤ r → ∀ f : ℕ → ℝ, ∀ y : ℕ,
      ((kirchhoffOpParam c s r)^[r] f) y =
        (kirchhoffEigenval s) ^ r * kirchhoffWeightParam c s r y * coprimeMean r f
  | 0, hr, _, _ => by omega
  | 1, _, f, y => by
      unfold kirchhoffWeightParam
      simp only [Function.iterate_one, pow_one]
      have hne : kirchhoffEigenval s ≠ 0 := (kirchhoffEigenval_pos hs).ne'
      have hmean1 : coprimeMean 1 (fun _ => (1 : ℝ)) = 1 := by
        have hc1 : coprimeClasses 1 = {1, 2} := by decide
        simp [coprimeMean, hc1]
      have hmul : kirchhoffOpParam c s 1 f y =
          kirchhoffOpParam c s 1 (fun _ => 1) y * coprimeMean 1 f := by
        have hpos : ∀ g : ℕ → ℝ, ∀ z : ℕ,
            kirchhoffOpParam 1 s 1 g z = kirchhoffOpParam 1 s 1 (fun _ => 1) z * coprimeMean 1 g := by
          intro g z
          rw [kirchhoffOpParam_one_pos_one_formula hs g z,
            kirchhoffOpParam_one_pos_one_formula hs (fun _ => 1) z, hmean1, mul_one]
        have hz_conj : ∀ w : ℕ, w < 3 → w % 3 ≠ 0 → ∃ u : ℕ, mulModThreePow c 1 u = w := by
          intro w hw hw3
          have hcm : c % 3 = 1 ∨ c % 3 = 2 := by omega
          have hwm : w = 1 ∨ w = 2 := by omega
          rcases hcm with h1 | h1 <;> rcases hwm with h2 | h2
          · exact ⟨1, by unfold mulModThreePow intModThreePow; omega⟩
          · exact ⟨2, by unfold mulModThreePow intModThreePow; omega⟩
          · exact ⟨2, by unfold mulModThreePow intModThreePow; omega⟩
          · exact ⟨1, by unfold mulModThreePow intModThreePow; omega⟩
        by_cases hy3 : y % 3 = 0
        · rw [kirchhoffOpParam_zero_of_dvd_three (by decide : 1 ≤ 1) hc hy3,
            kirchhoffOpParam_zero_of_dvd_three (by decide : 1 ≤ 1) hc hy3, zero_mul]
        · obtain ⟨u, hu⟩ := hz_conj (y % 3) (Nat.mod_lt y (by decide)) (by omega)
          rw [← kirchhoffOpParam_mod_eq c s 1 f y, ← kirchhoffOpParam_mod_eq c s 1 (fun _ => 1) y,
            show y % 3 ^ 1 = y % 3 by simp, ← hu,
            kirchhoffOpParam_odd_c_conjugacy (by decide : 1 ≤ 1) hc f u,
            kirchhoffOpParam_odd_c_conjugacy (by decide : 1 ≤ 1) hc (fun _ => 1) u,
            hpos (fun x => f (mulModThreePow c 1 x)) u, hpos (fun _ => 1) u,
            hmean1, mul_one, coprimeMean_conj (by decide : 1 ≤ 1) hc f]
      rw [hmul]
      field_simp [hne]
  | m + 2, _, f, y => by
      have hstep : ∀ g : ℕ → ℝ,
          ((kirchhoffOpParam c s (m + 2))^[m + 2] g) y =
            kirchhoffOpParam c s (m + 2)
              ((kirchhoffOpParam c s (m + 1))^[m + 1] (fibreAvg (m + 2) g)) y := fun g => by
        rw [Function.iterate_succ_apply', kirchhoffOpParam_eq_of_fibreAvg (by omega : 2 ≤ m + 2)]
        have hcongr : fibreAvg (m + 2) ((kirchhoffOpParam c s (m + 2))^[m + 1] g) =
            (kirchhoffOpParam c s (m + 1))^[m + 1] (fibreAvg (m + 2) g) :=
          funext (fibreAvg_iterate_kirchhoffOpParam hs (by omega : 2 ≤ m + 2) (m + 1) g)
        rw [hcongr]
      have hih_f := fun z =>
        kirchhoffOpParam_iterate_r_const_aux hs hc (m + 1) (by omega) (fibreAvg (m + 2) f) z
      have hih_1 := fun z =>
        kirchhoffOpParam_iterate_r_const_aux hs hc (m + 1) (by omega) (fibreAvg (m + 2) (fun _ => 1)) z
      have hmean_f : coprimeMean (m + 1) (fibreAvg (m + 2) f) = coprimeMean (m + 2) f :=
        coprimeMean_fibreAvg (by omega : 1 ≤ m + 1) f
      have hmean_1 : coprimeMean (m + 1) (fibreAvg (m + 2) (fun _ => 1)) = 1 := by
        have : fibreAvg (m + 2) (fun _ => (1 : ℝ)) = fun _ => 1 := by funext x; unfold fibreAvg; ring
        rw [this]; unfold coprimeMean
        have hne : ((coprimeClasses (m + 1)).card : ℝ) ≠ 0 := by
          rw [coprimeClasses_card (by omega : 1 ≤ m + 1)]; positivity
        simp [Finset.sum_const, nsmul_eq_mul, hne]
      have hrank1_f : ((kirchhoffOpParam c s (m + 2))^[m + 2] f) y =
          (kirchhoffEigenval s) ^ (m + 1) * coprimeMean (m + 2) f *
            kirchhoffOpParam c s (m + 2) (kirchhoffWeightParam c s (m + 1)) y := by
        rw [hstep f]
        have heq : (kirchhoffOpParam c s (m + 1))^[m + 1] (fibreAvg (m + 2) f) =
            fun z => ((kirchhoffEigenval s) ^ (m + 1) * coprimeMean (m + 2) f) *
              kirchhoffWeightParam c s (m + 1) z := by
          funext z; rw [hih_f z, hmean_f]; ring
        rw [heq, kirchhoffOpParam_smul]
      have hrank1_1 : ((kirchhoffOpParam c s (m + 2))^[m + 2] (fun _ => 1)) y =
          (kirchhoffEigenval s) ^ (m + 1) *
            kirchhoffOpParam c s (m + 2) (kirchhoffWeightParam c s (m + 1)) y := by
        rw [hstep (fun _ => 1)]
        have heq : (kirchhoffOpParam c s (m + 1))^[m + 1] (fibreAvg (m + 2) (fun _ => 1)) =
            fun z => (kirchhoffEigenval s) ^ (m + 1) * kirchhoffWeightParam c s (m + 1) z := by
          funext z; rw [hih_1 z, hmean_1, mul_one]
        rw [heq, kirchhoffOpParam_smul]
      have hne : (kirchhoffEigenval s) ^ (m + 2) ≠ 0 := pow_ne_zero _ (kirchhoffEigenval_pos hs).ne'
      unfold kirchhoffWeightParam
      rw [hrank1_f, hrank1_1, inv_pow]
      field_simp [hne]

/-- **Theorem 3 (All-`s` Universal `r`-Step Rank-`1` Nilpotency):** -/
theorem kirchhoffOpParam_iterate_r_eq_rank_one {c : ℤ} {s : ℝ} {r : ℕ}
    (hs : 0 < s) (hr : 1 ≤ r) (hc : c % 3 ≠ 0) (f : ℕ → ℝ) (y : ℕ) :
    ((kirchhoffOpParam c s r)^[r] f) y =
      (kirchhoffEigenval s) ^ r * kirchhoffWeightParam c s r y * coprimeMean r f :=
  kirchhoffOpParam_iterate_r_const_aux hs hc r hr f y

lemma coprimeMean_kirchhoffWeightParam {c : ℤ} {s : ℝ} {r : ℕ}
    (hs : 0 < s) (hr : 1 ≤ r) (hc : c % 3 ≠ 0) :
    coprimeMean r (kirchhoffWeightParam c s r) = 1 := by
  have hmean_iter : ∀ n : ℕ, ∀ f : ℕ → ℝ,
      coprimeMean r ((kirchhoffOpParam c s r)^[n] f) = (kirchhoffEigenval s) ^ n * coprimeMean r f := by
    intro n; induction n with
    | zero => intro f; simp
    | succ m ih =>
        intro f
        rw [Function.iterate_succ_apply', kirchhoffOpParam_preserves_coprimeMean_scaled hs hc hr, ih, pow_succ']
        ring
  have hmean_one : coprimeMean r (fun _ => (1 : ℝ)) = 1 := by
    unfold coprimeMean
    have hne : ((coprimeClasses r).card : ℝ) ≠ 0 := by rw [coprimeClasses_card hr]; positivity
    simp [Finset.sum_const, nsmul_eq_mul, hne]
  have hne : (kirchhoffEigenval s) ^ r ≠ 0 := pow_ne_zero _ (kirchhoffEigenval_pos hs).ne'
  unfold kirchhoffWeightParam coprimeMean
  rw [← Finset.mul_sum, mul_div_assoc]
  change (kirchhoffEigenval s)⁻¹ ^ r * coprimeMean r ((kirchhoffOpParam c s r)^[r] (fun _ => 1)) = 1
  rw [hmean_iter, hmean_one, mul_one, inv_pow, inv_mul_cancel₀ hne]

/-- **Eigenfunction Fixed-Point Identity (`K_r^{(c)}(s) h_r = λ_3(s) h_r`).** -/
theorem kirchhoffWeightParam_fixed {c : ℤ} {s : ℝ} {r : ℕ}
    (hs : 0 < s) (hr : 1 ≤ r) (hc : c % 3 ≠ 0) (y : ℕ) :
    kirchhoffOpParam c s r (kirchhoffWeightParam c s r) y =
      kirchhoffEigenval s * kirchhoffWeightParam c s r y := by
  have hcomm : ((kirchhoffOpParam c s r)^[r] (kirchhoffOpParam c s r (fun _ => 1))) y =
      kirchhoffOpParam c s r ((kirchhoffOpParam c s r)^[r] (fun _ => 1)) y := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  have hrk := kirchhoffOpParam_iterate_r_eq_rank_one hs hr hc (kirchhoffOpParam c s r (fun _ => 1)) y
  have hmean1 : coprimeMean r (kirchhoffOpParam c s r (fun _ => 1)) = kirchhoffEigenval s := by
    rw [kirchhoffOpParam_preserves_coprimeMean_scaled hs hc hr]
    have hne : ((coprimeClasses r).card : ℝ) ≠ 0 := by rw [coprimeClasses_card hr]; positivity
    simp [coprimeMean, Finset.sum_const, nsmul_eq_mul, hne]
  rw [hmean1] at hrk
  have hne : (kirchhoffEigenval s) ^ r ≠ 0 := pow_ne_zero _ (kirchhoffEigenval_pos hs).ne'
  unfold kirchhoffWeightParam
  rw [kirchhoffOpParam_smul, ← hcomm, hrk, inv_pow]
  have hw_def : kirchhoffWeightParam c s r y =
      (kirchhoffEigenval s ^ r)⁻¹ * ((kirchhoffOpParam c s r)^[r] (fun _ => 1) y) := by
    unfold kirchhoffWeightParam; rw [inv_pow]
  rw [hw_def]; field_simp [hne]

/-- **Exact Spectrum Theorem (`{λ_3(s), 0}` on `(ℤ / 3^r ℤ)^×`).** -/
theorem kirchhoffOpParam_spectrum_eigenval_or_zero {c : ℤ} {s : ℝ} {r : ℕ}
    (hs : 0 < s) (hr : 1 ≤ r) (hc : c % 3 ≠ 0) {f : ℕ → ℝ} {μ : ℝ}
    (hfnz : ∃ y ∈ coprimeClasses r, f y ≠ 0)
    (heig : ∀ y ∈ coprimeClasses r, kirchhoffOpParam c s r f y = μ * f y) :
    (μ = kirchhoffEigenval s ∧
      ∀ y ∈ coprimeClasses r, f y = coprimeMean r f * kirchhoffWeightParam c s r y) ∨
    (μ = 0 ∧ coprimeMean r f = 0) := by
  have hiter : ∀ n : ℕ, ∀ y ∈ coprimeClasses r,
      ((kirchhoffOpParam c s r)^[n] f) y = μ ^ n * f y := by
    intro n; induction n with
    | zero => intro y _; simp
    | succ m ih =>
        intro y hy
        rw [Function.iterate_succ_apply']
        have hcgr : kirchhoffOpParam c s r ((kirchhoffOpParam c s r)^[m] f) y =
            kirchhoffOpParam c s r (fun z => μ ^ m * f z) y :=
          kirchhoffOpParam_congr_mod (fun z hz hz3 => ih z (mem_coprimeClasses_iff.mpr ⟨hz, hz3⟩)) y
        rw [hcgr, kirchhoffOpParam_smul, heig y hy, pow_succ']; ring
  have hmean_eq : kirchhoffEigenval s * coprimeMean r f = μ * coprimeMean r f := by
    rw [← kirchhoffOpParam_preserves_coprimeMean_scaled hs hc hr]
    unfold coprimeMean
    rw [show ∑ y ∈ coprimeClasses r, kirchhoffOpParam c s r f y =
          ∑ y ∈ coprimeClasses r, μ * f y from Finset.sum_congr rfl heig,
        ← Finset.mul_sum, mul_div_assoc]
  by_cases hm0 : coprimeMean r f = 0
  · right
    refine ⟨?_, hm0⟩
    obtain ⟨y₀, hy₀, hfy₀⟩ := hfnz
    have hrk := kirchhoffOpParam_iterate_r_eq_rank_one hs hr hc f y₀
    rw [hiter r y₀ hy₀, hm0, mul_zero] at hrk
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hrk).resolve_right hfy₀)
  · left
    have hμ : μ = kirchhoffEigenval s := mul_right_cancel₀ hm0 hmean_eq.symm
    refine ⟨hμ, fun y hy => ?_⟩
    have hrk := kirchhoffOpParam_iterate_r_eq_rank_one hs hr hc f y
    rw [hiter r y hy, hμ] at hrk
    have hne : (kirchhoffEigenval s) ^ r ≠ 0 := pow_ne_zero _ (kirchhoffEigenval_pos hs).ne'
    exact mul_left_cancel₀ hne (by linarith only [hrk])

/-! ## 2. All-`s` Martingale Consistency & `L^2` Pythagoras Orthogonality -/

/-- **All-`s`, All-`3 ∤ c` Martingale Fibre Consistency (`F_{r+1} h_{r+1} = h_r`).** -/
theorem kirchhoffWeightParam_fibreAvg {c : ℤ} {s : ℝ} {r : ℕ}
    (hs : 0 < s) (hr : 1 ≤ r) (hc : c % 3 ≠ 0) (y : ℕ) :
    fibreAvg (r + 1) (kirchhoffWeightParam c s (r + 1)) y = kirchhoffWeightParam c s r y := by
  have hfavg_smul : ∀ α : ℝ, ∀ g : ℕ → ℝ,
      fibreAvg (r + 1) (fun x => α * g x) y = α * fibreAvg (r + 1) g y :=
    fun α g => fibreAvg_smul (r + 1) α g y
  have hfavg_one : fibreAvg (r + 1) (fun _ => (1 : ℝ)) = fun _ => 1 := by
    funext x; unfold fibreAvg; ring
  have hiter_eq : ∀ z : ℕ, ((kirchhoffOpParam c s r)^[r + 1] (fun _ => 1)) z =
      kirchhoffEigenval s * ((kirchhoffOpParam c s r)^[r] (fun _ => 1)) z := fun z => by
    rw [Function.iterate_succ_apply']
    have hne : kirchhoffEigenval s ≠ 0 := (kirchhoffEigenval_pos hs).ne'
    have hfix := kirchhoffWeightParam_fixed hs hr hc z
    unfold kirchhoffWeightParam at hfix
    rw [kirchhoffOpParam_smul] at hfix
    have hpne : (kirchhoffEigenval s)⁻¹ ^ r ≠ 0 := pow_ne_zero _ (inv_ne_zero hne)
    exact mul_left_cancel₀ hpne (by linarith only [hfix])
  have hne : kirchhoffEigenval s ≠ 0 := (kirchhoffEigenval_pos hs).ne'
  unfold kirchhoffWeightParam
  rw [hfavg_smul, fibreAvg_iterate_kirchhoffOpParam hs (by omega : 2 ≤ r + 1) (r + 1) (fun _ => 1) y,
    Nat.add_sub_cancel, hfavg_one, hiter_eq y, pow_succ']
  field_simp [hne]

/-- **All-`s`, All-`3 ∤ c` Martingale `L^2` Pythagoras Orthogonality (`∀ r ≥ 1`).** -/
theorem kirchhoffWeightParam_l2_pythagoras {c : ℤ} {s : ℝ}
    (hs : 0 < s) (hc : c % 3 ≠ 0) {r : ℕ} (hr : 1 ≤ r) :
    coprimeMean r (fun y => (kirchhoffWeightParam c s r y) ^ 2) =
      coprimeMean 1 (fun y => (kirchhoffWeightParam c s 1 y) ^ 2) +
        ∑ j ∈ Finset.Icc 2 r, coprimeMean j (fun y => (paramTopTritFluc c s j y) ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  clear hr
  induction m with
  | zero => simp
  | succ n ih =>
      have hcross : ∑ y ∈ coprimeClasses (n + 2),
          kirchhoffWeightParam c s (n + 1) y * paramTopTritFluc c s (n + 2) y = 0 := by
        rw [sum_coprimeClasses_succ (by omega : 1 ≤ n + 1)]
        refine Finset.sum_eq_zero fun y₀ hy₀ => ?_
        have hmod1 : kirchhoffWeightParam c s (n + 1) (y₀ + 3 ^ (n + 1)) =
            kirchhoffWeightParam c s (n + 1) y₀ := by
          rw [← kirchhoffWeightParam_mod_eq c s (by omega : 1 ≤ n + 1), Nat.add_mod_right,
            kirchhoffWeightParam_mod_eq c s (by omega : 1 ≤ n + 1)]
        have hmod2 : kirchhoffWeightParam c s (n + 1) (y₀ + 2 * 3 ^ (n + 1)) =
            kirchhoffWeightParam c s (n + 1) y₀ := by
          rw [← kirchhoffWeightParam_mod_eq c s (by omega : 1 ≤ n + 1), Nat.add_mul_mod_self_right,
            kirchhoffWeightParam_mod_eq c s (by omega : 1 ≤ n + 1)]
        have hfavg := kirchhoffWeightParam_fibreAvg hs (by omega : 1 ≤ n + 1) hc y₀
        unfold fibreAvg at hfavg
        rw [Nat.add_sub_cancel, Nat.mod_eq_of_lt (mem_coprimeClasses_iff.mp hy₀).1] at hfavg
        unfold paramTopTritFluc
        simp only [show n + 2 - 1 = n + 1 by omega]
        rw [hmod1, hmod2]
        have hsum0 : (kirchhoffWeightParam c s (n + 2) y₀ - kirchhoffWeightParam c s (n + 1) y₀) +
            (kirchhoffWeightParam c s (n + 2) (y₀ + 3 ^ (n + 1)) - kirchhoffWeightParam c s (n + 1) y₀) +
            (kirchhoffWeightParam c s (n + 2) (y₀ + 2 * 3 ^ (n + 1)) - kirchhoffWeightParam c s (n + 1) y₀) = 0 := by
          linarith only [hfavg]
        have hm := mul_eq_zero_of_right (kirchhoffWeightParam c s (n + 1) y₀) hsum0
        linarith only [hm]
      have hsq : ∀ y : ℕ, (kirchhoffWeightParam c s (n + 2) y) ^ 2 =
          (kirchhoffWeightParam c s (n + 1) y) ^ 2 +
          2 * (kirchhoffWeightParam c s (n + 1) y * paramTopTritFluc c s (n + 2) y) +
          (paramTopTritFluc c s (n + 2) y) ^ 2 := fun y => by
        unfold paramTopTritFluc; simp only [show n + 2 - 1 = n + 1 by omega]; ring
      have hprev_lift : ∑ y ∈ coprimeClasses (n + 2), (kirchhoffWeightParam c s (n + 1) y) ^ 2 =
          3 * ∑ y₀ ∈ coprimeClasses (n + 1), (kirchhoffWeightParam c s (n + 1) y₀) ^ 2 := by
        rw [sum_coprimeClasses_succ (by omega : 1 ≤ n + 1), Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₀ _ => ?_
        have hmod1 : kirchhoffWeightParam c s (n + 1) (y₀ + 3 ^ (n + 1)) =
            kirchhoffWeightParam c s (n + 1) y₀ := by
          rw [← kirchhoffWeightParam_mod_eq c s (by omega : 1 ≤ n + 1), Nat.add_mod_right,
            kirchhoffWeightParam_mod_eq c s (by omega : 1 ≤ n + 1)]
        have hmod2 : kirchhoffWeightParam c s (n + 1) (y₀ + 2 * 3 ^ (n + 1)) =
            kirchhoffWeightParam c s (n + 1) y₀ := by
          rw [← kirchhoffWeightParam_mod_eq c s (by omega : 1 ≤ n + 1), Nat.add_mul_mod_self_right,
            kirchhoffWeightParam_mod_eq c s (by omega : 1 ≤ n + 1)]
        rw [hmod1, hmod2]; ring
      have hcard_rel : ((coprimeClasses (n + 2)).card : ℝ) = 3 * ((coprimeClasses (n + 1)).card : ℝ) := by
        rw [coprimeClasses_card (by omega : 1 ≤ n + 2), coprimeClasses_card (by omega : 1 ≤ n + 1)]
        simp only [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega]
        push_cast; rw [pow_succ']; ring
      have hne : ((coprimeClasses (n + 1)).card : ℝ) ≠ 0 := by
        rw [coprimeClasses_card (by omega : 1 ≤ n + 1)]; positivity
      have hstep : coprimeMean (n + 2) (fun y => (kirchhoffWeightParam c s (n + 2) y) ^ 2) =
          coprimeMean (n + 1) (fun y => (kirchhoffWeightParam c s (n + 1) y) ^ 2) +
          coprimeMean (n + 2) (fun y => (paramTopTritFluc c s (n + 2) y) ^ 2) := by
        unfold coprimeMean
        simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero,
          hprev_lift, add_div]
        congr 1; rw [hcard_rel]; field_simp [hne]
      rw [hstep, ih, Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 2)]
      ring

/-! ## 3. Unconditional `#421` Odd-`c` Transfer (`L^2`, `L^p`, Orlicz `L log L`) -/

private lemma coprimeMean_comp_kirchhoffWeight_all_c {c : ℤ} {r : ℕ}
    (hr : 1 ≤ r) (hc : c % 3 ≠ 0) (φ : ℝ → ℝ) :
    coprimeMean r (fun y => φ (kirchhoffWeight c r y)) =
      coprimeMean r (fun y => φ ((2 / 21 : ℝ) * towerEigVec r y)) := by
  rw [← coprimeMean_conj hr hc (fun y => φ (kirchhoffWeight c r y))]
  unfold coprimeMean; congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only
  rw [kirchhoffWeight_odd_c_conjugacy hr hc y, kirchhoffWeight_pos_one_eq_two_div_21_towerEigVec r hr y]

private lemma towerEigVec_nonneg' {r : ℕ} (hr : 1 ≤ r) (y : ℕ) : 0 ≤ towerEigVec r y := by
  by_cases h3 : y % 3 = 0
  · rw [towerEigVec_zero_of_dvd_three hr h3]
  · exact le_trans (by positivity) (towerEigVec_pos hr h3).1

/-- **Unconditional Polynomial `L^2` Bound for All `3 ∤ c` (`0` Premises, `#421` + `#623`).** -/
theorem kirchhoffWeight_all_c_l2_poly_bound :
    ∃ C_L2 : ℝ, 0 < C_L2 ∧ ∀ {c : ℤ} {r : ℕ}, 1 ≤ r → c % 3 ≠ 0 →
      coprimeMean r (fun y => (kirchhoffWeight c r y) ^ 2) ≤ C_L2 * ((r + 1 : ℕ) : ℝ) ^ 5 := by
  obtain ⟨C₀, hC₀, hbd⟩ := unconditional_towerEigVec_l2_poly_bound
  refine ⟨(2 / 21 : ℝ) ^ 2 * C₀, by positivity, fun {c} {r} hr hc => ?_⟩
  rw [coprimeMean_comp_kirchhoffWeight_all_c hr hc (fun x => x ^ 2)]
  have hpull : coprimeMean r (fun y => ((2 / 21 : ℝ) * towerEigVec r y) ^ 2) =
      (2 / 21 : ℝ) ^ 2 * coprimeMean r (fun y => (towerEigVec r y) ^ 2) := by
    unfold coprimeMean; simp_rw [mul_pow, ← Finset.mul_sum]; ring
  rw [hpull, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbd hr) (by positivity)

/-- **Unconditional Uniform Subcritical `L^p` Bound for All `3 ∤ c` (`1 < p < 2`, `0` Premises).** -/
theorem kirchhoffWeight_all_c_lp_uniform_bound {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ {c : ℤ} {r : ℕ}, 1 ≤ r → c % 3 ≠ 0 →
      coprimeMean r (fun y => (kirchhoffWeight c r y) ^ p) ≤ C_p := by
  obtain ⟨C₀, hC₀, hbd⟩ := unconditional_towerEigVec_lp_uniform_bound hp1 hp2
  refine ⟨(2 / 21 : ℝ) ^ p * C₀, by positivity, fun {c} {r} hr hc => ?_⟩
  rw [coprimeMean_comp_kirchhoffWeight_all_c hr hc (fun x => x ^ p)]
  have hpull : coprimeMean r (fun y => ((2 / 21 : ℝ) * towerEigVec r y) ^ p) =
      (2 / 21 : ℝ) ^ p * coprimeMean r (fun y => (towerEigVec r y) ^ p) := by
    unfold coprimeMean
    have heq : ∀ y : ℕ, ((2 / 21 : ℝ) * towerEigVec r y) ^ p =
        (2 / 21 : ℝ) ^ p * (towerEigVec r y) ^ p :=
      fun y => Real.mul_rpow (by norm_num) (towerEigVec_nonneg' hr y)
    simp_rw [heq, ← Finset.mul_sum]; ring
  rw [hpull]
  exact mul_le_mul_of_nonneg_left (hbd r hr) (by positivity)

/-- **Unconditional Uniform Orlicz `L log L` Bound for All `3 ∤ c` (`0` Premises).** -/
theorem kirchhoffWeight_all_c_orlicz_llogl_uniform_bound :
    ∃ C_orl : ℝ, 0 < C_orl ∧ ∀ {c : ℤ} {r : ℕ}, 1 ≤ r → c % 3 ≠ 0 →
      coprimeMean r (fun y => kirchhoffWeight c r y * Real.log (max (kirchhoffWeight c r y) 1)) ≤ C_orl := by
  obtain ⟨C₀, hC₀, hbd⟩ := unconditional_towerEigVec_orlicz_llogl_uniform_bound
  refine ⟨(2 / 21 : ℝ) * C₀, by positivity, fun {c} {r} hr hc => ?_⟩
  rw [coprimeMean_comp_kirchhoffWeight_all_c hr hc (fun x => x * Real.log (max x 1))]
  have hpt : ∀ y ∈ coprimeClasses r,
      ((2 / 21 : ℝ) * towerEigVec r y) * Real.log (max ((2 / 21 : ℝ) * towerEigVec r y) 1) ≤
        (2 / 21 : ℝ) * (towerEigVec r y * Real.log (max (towerEigVec r y) 1)) := by
    intro y _
    have hv_nn : 0 ≤ towerEigVec r y := towerEigVec_nonneg' hr y
    have hle : max ((2 / 21 : ℝ) * towerEigVec r y) 1 ≤ max (towerEigVec r y) 1 :=
      max_le_max (by linarith) le_rfl
    have hpos : 0 < max ((2 / 21 : ℝ) * towerEigVec r y) 1 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hlog := Real.log_le_log hpos hle
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hv_nn) (by norm_num)
  have hmean : coprimeMean r (fun y => ((2 / 21 : ℝ) * towerEigVec r y) *
      Real.log (max ((2 / 21 : ℝ) * towerEigVec r y) 1)) ≤
      (2 / 21 : ℝ) * coprimeMean r (fun y => towerEigVec r y * Real.log (max (towerEigVec r y) 1)) := by
    unfold coprimeMean
    have hsum := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg ((coprimeClasses r).card))
    linarith only [hdiv, mul_div_assoc (2 / 21 : ℝ)
      (∑ y ∈ coprimeClasses r, towerEigVec r y * Real.log (max (towerEigVec r y) 1))
      ((coprimeClasses r).card : ℝ)]
  exact hmean.trans (mul_le_mul_of_nonneg_left (hbd r hr) (by norm_num))

/-! ## 4. Sharp Kakutani Singularity Threshold at `s_sing = log_2(3 / 2)` -/

/-- Exact level-to-level operator recurrence `h_r = λ_3(s)^(-1) * K_r(s) h_{r-1}` (`r ≥ 2`). -/
theorem kirchhoffWeightParam_succ_eq_scaled_op {c : ℤ} {s : ℝ} {r : ℕ}
    (hs : 0 < s) (hr : 2 ≤ r) (y : ℕ) :
    kirchhoffWeightParam c s r y =
      (kirchhoffEigenval s)⁻¹ * kirchhoffOpParam c s r (kirchhoffWeightParam c s (r - 1)) y := by
  have hfavg_one : fibreAvg r (fun _ => (1 : ℝ)) = fun _ => 1 := by
    funext x; unfold fibreAvg; ring
  have hiter_eq : ∀ z : ℕ,
      ((kirchhoffOpParam c s r)^[r] (fun _ => 1)) z =
        kirchhoffOpParam c s r ((kirchhoffOpParam c s (r - 1))^[r - 1] (fun _ => 1)) z := fun z => by
    have hs1 : ((kirchhoffOpParam c s r)^[r] (fun _ => 1)) z =
        kirchhoffOpParam c s r ((kirchhoffOpParam c s r)^[r - 1] (fun _ => 1)) z := by
      have hfn : (kirchhoffOpParam c s r)^[r] (fun _ => 1) =
          kirchhoffOpParam c s r ((kirchhoffOpParam c s r)^[r - 1] (fun _ => 1)) := by
        obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        exact Function.iterate_succ_apply' (kirchhoffOpParam c s (k + 1)) k (fun _ => 1)
      exact congrFun hfn z
    rw [hs1, kirchhoffOpParam_eq_of_fibreAvg hr]
    exact kirchhoffOpParam_congr_mod (fun x _ _ => by
      rw [fibreAvg_iterate_kirchhoffOpParam hs hr (r - 1) (fun _ => 1) x, hfavg_one]) z
  unfold kirchhoffWeightParam
  rw [hiter_eq y, kirchhoffOpParam_smul]
  have hpow_r : (kirchhoffEigenval s)⁻¹ ^ r = (kirchhoffEigenval s)⁻¹ * (kirchhoffEigenval s)⁻¹ ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  rw [hpow_r, mul_assoc]

private lemma corner_step_lower {s : ℝ} (hs : 0 < s) {r : ℕ} (hr : 2 ≤ r) :
    3 * (1 - (2 : ℝ) ^ (-s)) * kirchhoffWeightParam 1 s (r - 1) (3 ^ (r - 1) - 1) ≤
      kirchhoffWeightParam 1 s r (3 ^ r - 1) := by
  rw [kirchhoffWeightParam_succ_eq_scaled_op hs hr, kirchhoffOpParam_collapsed_to_prev hs hr]
  set P' : ℕ := 2 * 3 ^ (r - 1)
  have hP'_pos : 1 ≤ P' := Nat.mul_pos (by decide) (pow_pos (by decide) (r - 1))
  have hterm_nn : ∀ b ∈ Finset.Icc 1 P',
      0 ≤ (let num₀ : ℤ := (2 : ℤ) ^ b * (((3 ^ r - 1) % 3 ^ r : ℕ) : ℤ) - 1
           if num₀ % 3 = 0 ∧ intModThreePow (r - 1) (num₀ / 3) % 3 ≠ 0 then
             kirchhoffStepWeight s P' b *
               fibreAvg r (kirchhoffWeightParam 1 s (r - 1)) (intModThreePow (r - 1) (num₀ / 3))
           else 0) := by
    intro b _; dsimp only
    split_ifs
    · refine mul_nonneg (kirchhoffStepWeight_pos hs hP'_pos).le ?_
      unfold fibreAvg
      have hnn := kirchhoffWeightParam_nonneg (c := 1) (r := r - 1) hs
      set idx := intModThreePow (r - 1) (((2 : ℤ) ^ b * (((3 ^ r - 1) % 3 ^ r : ℕ) : ℤ) - 1) / 3)
      linarith [hnn (idx % 3 ^ (r - 1)), hnn (idx % 3 ^ (r - 1) + 3 ^ (r - 1)),
        hnn (idx % 3 ^ (r - 1) + 2 * 3 ^ (r - 1))]
    · exact le_rfl
  have hsingle := Finset.single_le_sum hterm_nn (Finset.mem_Icc.mpr ⟨le_rfl, hP'_pos⟩)
  have h3r_pos : 1 ≤ 3 ^ r := pow_pos (by decide : 0 < 3) r
  have h3p_pos : 1 ≤ 3 ^ (r - 1) := pow_pos (by decide : 0 < 3) (r - 1)
  have h3_dvd : 3 ∣ 3 ^ (r - 1) := dvd_pow_self 3 (by omega)
  have hmod_y : (3 ^ r - 1) % 3 ^ r = 3 ^ r - 1 := Nat.mod_eq_of_lt (by omega)
  have hpow3 : (3 : ℤ) ^ r = 3 * (3 : ℤ) ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hnum_eq : (2 : ℤ) ^ 1 * (((3 ^ r - 1 : ℕ) : ℤ)) - 1 = 3 * (2 * (3 : ℤ) ^ (r - 1) - 1) := by
    have hcast : ((3 ^ r - 1 : ℕ) : ℤ) = (3 : ℤ) ^ r - 1 := by
      rw [Nat.cast_sub h3r_pos]; push_cast; rfl
    rw [hcast, hpow3]; ring
  have hmod3_0 : ((2 : ℤ) ^ 1 * (((3 ^ r - 1 : ℕ) : ℤ)) - 1) % 3 = 0 := by
    rw [hnum_eq, Int.mul_emod_right]
  have hdiv_eq : ((2 : ℤ) ^ 1 * (((3 ^ r - 1 : ℕ) : ℤ)) - 1) / 3 = 2 * (3 : ℤ) ^ (r - 1) - 1 := by
    rw [hnum_eq, Int.mul_ediv_cancel_left _ (by decide : (3 : ℤ) ≠ 0)]
  have hx_eq : intModThreePow (r - 1) (2 * (3 : ℤ) ^ (r - 1) - 1) = 3 ^ (r - 1) - 1 := by
    rw [show 2 * (3 : ℤ) ^ (r - 1) - 1 = ((3 : ℤ) ^ (r - 1) - 1) + 1 * (3 : ℤ) ^ (r - 1) by ring,
      intModThreePow_add_mul]
    unfold intModThreePow
    have hnn : 0 ≤ (3 : ℤ) ^ (r - 1) - 1 := by
      have : (1 : ℤ) ≤ (3 : ℤ) ^ (r - 1) := by exact_mod_cast h3p_pos
      linarith
    have hlt : (3 : ℤ) ^ (r - 1) - 1 < (3 : ℤ) ^ (r - 1) := by linarith
    rw [Int.emod_eq_of_lt hnn hlt]
    have : ((3 : ℤ) ^ (r - 1) - 1) = ((3 ^ (r - 1) - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub h3p_pos]; push_cast; rfl
    rw [this]; exact Int.toNat_natCast _
  have hx_nd3 : (3 ^ (r - 1) - 1) % 3 ≠ 0 := by
    obtain ⟨m, hm⟩ := h3_dvd
    have hm1 : 1 ≤ m := by omega
    rw [hm]; omega
  have hfavg_eq : fibreAvg r (kirchhoffWeightParam 1 s (r - 1)) (3 ^ (r - 1) - 1) =
      kirchhoffWeightParam 1 s (r - 1) (3 ^ (r - 1) - 1) := by
    have hm1 : kirchhoffWeightParam 1 s (r - 1) (3 ^ (r - 1) - 1 + 3 ^ (r - 1)) =
        kirchhoffWeightParam 1 s (r - 1) (3 ^ (r - 1) - 1) := by
      rw [← kirchhoffWeightParam_mod_eq 1 s (by omega : 1 ≤ r - 1), Nat.add_mod_right,
        kirchhoffWeightParam_mod_eq 1 s (by omega : 1 ≤ r - 1)]
    have hm2 : kirchhoffWeightParam 1 s (r - 1) (3 ^ (r - 1) - 1 + 2 * 3 ^ (r - 1)) =
        kirchhoffWeightParam 1 s (r - 1) (3 ^ (r - 1) - 1) := by
      rw [← kirchhoffWeightParam_mod_eq 1 s (by omega : 1 ≤ r - 1), Nat.add_mul_mod_self_right,
        kirchhoffWeightParam_mod_eq 1 s (by omega : 1 ≤ r - 1)]
    unfold fibreAvg
    rw [Nat.mod_eq_of_lt (by omega : 3 ^ (r - 1) - 1 < 3 ^ (r - 1)), hm1, hm2]; ring
  dsimp only at hsingle
  rw [hmod_y, hmod3_0, hdiv_eq, hx_eq, ite_eq_left ⟨rfl, hx_nd3⟩, hfavg_eq] at hsingle
  have hw_lb : kirchhoffEigenval s * (3 * (1 - (2 : ℝ) ^ (-s))) ≤ kirchhoffStepWeight s P' 1 := by
    set X : ℝ := (2 : ℝ) ^ (s * (P' : ℝ))
    have hX_gt : (1 : ℝ) < X := two_rpow_gt_one (mul_pos hs (by exact_mod_cast (by omega : 0 < P')))
    have hX_pos : 0 < X := by linarith
    have h2s_gt : (1 : ℝ) < (2 : ℝ) ^ s := two_rpow_gt_one hs
    have h2s_pos : 0 < (2 : ℝ) ^ s := by linarith
    have hlhs : kirchhoffEigenval s * (3 * (1 - (2 : ℝ) ^ (-s))) = (3 : ℝ) ^ s * (2 : ℝ) ^ (-s) := by
      unfold kirchhoffEigenval
      have h3s : (3 : ℝ) ^ (s - 1) * 3 = (3 : ℝ) ^ s := by
        calc (3 : ℝ) ^ (s - 1) * 3 = (3 : ℝ) ^ (s - 1) * (3 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (3 : ℝ) ^ ((s - 1) + 1) := (Real.rpow_add (by norm_num) _ _).symm
          _ = (3 : ℝ) ^ s := by ring_nf
      have h1m : 1 - (2 : ℝ) ^ (-s) = ((2 : ℝ) ^ s - 1) / (2 : ℝ) ^ s := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; field_simp [h2s_pos.ne']
      rw [h1m, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [h2s_pos.ne', (sub_pos.mpr h2s_gt).ne']
      linarith [h3s]
    have hnum_w : (2 : ℝ) ^ (s * ((P' - 1 : ℕ) : ℝ)) = X * (2 : ℝ) ^ (-s) := by
      have : s * ((P' - 1 : ℕ) : ℝ) = s * (P' : ℝ) + (-s) := by
        rw [Nat.cast_sub hP'_pos, Nat.cast_one]; ring
      rw [this, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    unfold kirchhoffStepWeight
    rw [hlhs, hnum_w]
    have hratio : (1 : ℝ) ≤ X / (X - 1) := (one_le_div (sub_pos.mpr hX_gt)).mpr (by linarith)
    calc (3 : ℝ) ^ s * (2 : ℝ) ^ (-s)
        = (3 : ℝ) ^ s * (2 : ℝ) ^ (-s) * 1 := by ring
      _ ≤ (3 : ℝ) ^ s * (2 : ℝ) ^ (-s) * (X / (X - 1)) :=
          mul_le_mul_of_nonneg_left hratio (mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le
            (Real.rpow_pos_of_pos (by norm_num) _).le)
      _ = (3 : ℝ) ^ s * (X * (2 : ℝ) ^ (-s)) / (X - 1) := by ring
  have hlam_inv_nn : 0 ≤ (kirchhoffEigenval s)⁻¹ := inv_nonneg.mpr (kirchhoffEigenval_pos hs).le
  have hlam_ne : kirchhoffEigenval s ≠ 0 := (kirchhoffEigenval_pos hs).ne'
  set rhsSum := ∑ b ∈ Finset.Icc 1 P',
    let num₀ : ℤ := (2 : ℤ) ^ b * (((3 ^ r - 1) % 3 ^ r : ℕ) : ℤ) - 1
    if num₀ % 3 = 0 ∧ intModThreePow (r - 1) (num₀ / 3) % 3 ≠ 0 then
      kirchhoffStepWeight s P' b *
        fibreAvg r (kirchhoffWeightParam 1 s (r - 1)) (intModThreePow (r - 1) (num₀ / 3))
    else 0
  have h1 : 3 * (1 - (2 : ℝ) ^ (-s)) * kirchhoffWeightParam 1 s (r - 1) (3 ^ (r - 1) - 1) =
      (kirchhoffEigenval s)⁻¹ *
        ((kirchhoffEigenval s * (3 * (1 - (2 : ℝ) ^ (-s)))) *
          kirchhoffWeightParam 1 s (r - 1) (3 ^ (r - 1) - 1)) := by field_simp [hlam_ne]
  have h2 : (kirchhoffEigenval s)⁻¹ *
        ((kirchhoffEigenval s * (3 * (1 - (2 : ℝ) ^ (-s)))) *
          kirchhoffWeightParam 1 s (r - 1) (3 ^ (r - 1) - 1)) ≤
      (kirchhoffEigenval s)⁻¹ *
        (kirchhoffStepWeight s P' 1 * kirchhoffWeightParam 1 s (r - 1) (3 ^ (r - 1) - 1)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hw_lb (kirchhoffWeightParam_nonneg hs _)) hlam_inv_nn
  have h3 : (kirchhoffEigenval s)⁻¹ *
        (kirchhoffStepWeight s P' 1 * kirchhoffWeightParam 1 s (r - 1) (3 ^ (r - 1) - 1)) ≤
      (kirchhoffEigenval s)⁻¹ * rhsSum :=
    mul_le_mul_of_nonneg_left (by simpa [rhsSum, hmod_y] using hsingle) hlam_inv_nn
  exact h1.trans_le (h2.trans h3)

/-- **Universal Corner Geometric Lower Bound (`∀ s > 0, r ≥ 1, c : ℤ, c % 3 ≠ 0`).** -/
theorem kirchhoffWeightParam_corner_geom_lower_all_c {c : ℤ} {s : ℝ} {r : ℕ}
    (hs : 0 < s) (hr : 1 ≤ r) (hc : c % 3 ≠ 0) :
    (2 * (2 : ℝ) ^ s / (1 + (2 : ℝ) ^ s)) * (3 * (1 - (2 : ℝ) ^ (-s))) ^ (r - 1) ≤
      kirchhoffWeightParam c s r (mulModThreePow c r (3 ^ r - 1)) := by
  rw [kirchhoffWeightParam_odd_c_conjugacy hr hc]
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  clear hr
  induction m with
  | zero =>
      simp only [Nat.add_sub_cancel, pow_zero, mul_one, show 3 ^ 1 - 1 = 2 by decide]
      rw [kirchhoffWeightParam_one_pos_one hs 2]
      simp
  | succ n ih =>
      have hw_nn : 0 ≤ 3 * (1 - (2 : ℝ) ^ (-s)) := by
        have hlt : (2 : ℝ) ^ (-s) < 1 := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          exact inv_lt_one_of_one_lt₀ (two_rpow_gt_one hs)
        linarith
      have h1 : (2 * (2 : ℝ) ^ s / (1 + (2 : ℝ) ^ s)) * (3 * (1 - (2 : ℝ) ^ (-s))) ^ (n + 1) =
          (3 * (1 - (2 : ℝ) ^ (-s))) *
            ((2 * (2 : ℝ) ^ s / (1 + (2 : ℝ) ^ s)) * (3 * (1 - (2 : ℝ) ^ (-s))) ^ n) := by
        rw [pow_succ]; ring
      have h2 := mul_le_mul_of_nonneg_left ih hw_nn
      have h3 := corner_step_lower hs (by omega : 2 ≤ n + 2)
      exact h1.trans_le (h2.trans (by simpa [Nat.add_sub_cancel] using h3))

/-- **Exact Kakutani Singularity Threshold Characterisation (`s_sing = log_2(3 / 2)`).** -/
theorem corner_growth_factor_gt_one_iff {s : ℝ} :
    (1 < 3 * (1 - (2 : ℝ) ^ (-s)) ↔ sSingThreeHalves < s) ∧
    3 * (1 - (2 : ℝ) ^ (-sSingThreeHalves)) = 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hval : (2 : ℝ) ^ (-sSingThreeHalves) = 2 / 3 := by
    unfold sSingThreeHalves
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog_inv : -Real.log (3 / 2) = Real.log (2 / 3) := by
      rw [← Real.log_inv]; norm_num
    have hexp : Real.log 2 * -(Real.log (3 / 2) / Real.log 2) = Real.log (2 / 3) := by
      rw [show -(Real.log (3 / 2) / Real.log 2) = (-Real.log (3 / 2)) / Real.log 2 by ring,
        hlog_inv, mul_div_cancel₀ _ hlog2.ne']
    rw [hexp, Real.exp_log (by norm_num : (0 : ℝ) < 2 / 3)]
  refine ⟨?_, by rw [hval]; norm_num⟩
  constructor
  · intro h
    have hlt : (2 : ℝ) ^ (-s) < (2 : ℝ) ^ (-sSingThreeHalves) := by rw [hval]; linarith
    have hneg : -s < -sSingThreeHalves :=
      (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hlt
    linarith
  · intro h
    have hneg : -s < -sSingThreeHalves := by linarith
    have hlt : (2 : ℝ) ^ (-s) < (2 : ℝ) ^ (-sSingThreeHalves) :=
      (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr hneg
    rw [hval] at hlt; linarith

/-- **Universal `L^∞` Divergence Above `s_sing = log_2(3 / 2)` for Every `3 ∤ c`.** -/
theorem kirchhoffWeightParam_unbounded_of_gt_log2_three_halves {c : ℤ} {s : ℝ}
    (hs : sSingThreeHalves < s) (hc : c % 3 ≠ 0) (M : ℝ) :
    ∃ r : ℕ, 1 ≤ r ∧ ∃ y ∈ coprimeClasses r, M ≤ kirchhoffWeightParam c s r y := by
  have hs_pos : 0 < s := lt_trans
    (div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))) hs
  set α : ℝ := 3 * (1 - (2 : ℝ) ^ (-s))
  set c₀ : ℝ := 2 * (2 : ℝ) ^ s / (1 + (2 : ℝ) ^ s)
  have hα : 1 < α := corner_growth_factor_gt_one_iff.1.mpr hs
  have hc₀ : 0 < c₀ := div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _))
    (by linarith [two_rpow_gt_one hs_pos])
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (M / c₀) hα
  refine ⟨m + 1, by omega, mulModThreePow c (m + 1) (3 ^ (m + 1) - 1), ?_, ?_⟩
  · refine mulModThreePow_mem_coprimeClasses (by omega) hc ?_
    have : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (by omega)
    have : 1 ≤ 3 ^ (m + 1) := pow_pos (by decide : 0 < 3) (m + 1)
    omega
  · have hlow := kirchhoffWeightParam_corner_geom_lower_all_c hs_pos (by omega : 1 ≤ m + 1) hc
    simp only [Nat.add_sub_cancel] at hlow
    have hM : M ≤ c₀ * α ^ m := by
      have := (div_le_iff₀ hc₀).mp hm.le
      linarith
    exact hM.trans hlow

/-! ## 5. Principal Declaration `#624` (`0` Axioms, Honest Non-Closure) -/

/-- **Principal `#624` Bundle (`0` Axioms, `Side A` / `Side B`):**
Universal all-`s > 0`, all-`r ≥ 1`, all-`3 ∤ c` parametric `3`-adic Kirchhoff operator theory:
fibre commutation, `r`-step rank-`1` nilpotency with eigenvalue `λ_3(s) = 3^(s - 1) / (2^s - 1)`,
exact spectrum, odd-`c` conjugacy, martingale `L^2` Pythagoras orthogonality, exact recovery of
`#623` at `s = 1`, unconditional `#421` `L^2` / subcritical `L^p` / Orlicz `L log L` transfer to
every `3 ∤ c`, sharp Kakutani singularity threshold at `s_sing = log_2(3 / 2)`, and explicit
`collatz_conjecture_closed = false`. -/
theorem parametric_kirchhoff_nilpotency_lp_odd_c_transfer_and_kakutani_threshold_core :
    (∀ (c : ℤ) (s : ℝ) (r : ℕ), 0 < s → 2 ≤ r → ∀ (f : ℕ → ℝ) (y : ℕ),
      kirchhoffOpParam c s r f y = kirchhoffOpParam c s r (fibreAvg r f) y ∧
      fibreAvg r (kirchhoffOpParam c s r f) y = kirchhoffOpParam c s (r - 1) (fibreAvg r f) y) ∧
    (∀ (c : ℤ) (s : ℝ) (r : ℕ), 0 < s → 1 ≤ r → c % 3 ≠ 0 → ∀ (f : ℕ → ℝ) (y : ℕ),
      ((kirchhoffOpParam c s r)^[r] f) y =
        (kirchhoffEigenval s) ^ r * kirchhoffWeightParam c s r y * coprimeMean r f ∧
      kirchhoffOpParam c s r (kirchhoffWeightParam c s r) y =
        kirchhoffEigenval s * kirchhoffWeightParam c s r y ∧
      kirchhoffWeightParam c s r (mulModThreePow c r y) = kirchhoffWeightParam 1 s r y ∧
      kirchhoffWeightParam c 1 r y = kirchhoffWeight c r y) ∧
    (∀ (c : ℤ) (s : ℝ) (r : ℕ), 0 < s → 1 ≤ r → c % 3 ≠ 0 →
      coprimeMean r (kirchhoffWeightParam c s r) = 1 ∧
      coprimeMean r (fun y => (kirchhoffWeightParam c s r y) ^ 2) =
        coprimeMean 1 (fun y => (kirchhoffWeightParam c s 1 y) ^ 2) +
          ∑ j ∈ Finset.Icc 2 r, coprimeMean j (fun y => (paramTopTritFluc c s j y) ^ 2)) ∧
    ((∃ C_L2 : ℝ, 0 < C_L2 ∧ ∀ {c : ℤ} {r : ℕ}, 1 ≤ r → c % 3 ≠ 0 →
        coprimeMean r (fun y => (kirchhoffWeight c r y) ^ 2) ≤ C_L2 * ((r + 1 : ℕ) : ℝ) ^ 5) ∧
     (∀ {p : ℝ}, 1 < p → p < 2 → ∃ C_p : ℝ, 0 < C_p ∧ ∀ {c : ℤ} {r : ℕ}, 1 ≤ r → c % 3 ≠ 0 →
        coprimeMean r (fun y => (kirchhoffWeight c r y) ^ p) ≤ C_p) ∧
     (∃ C_orl : ℝ, 0 < C_orl ∧ ∀ {c : ℤ} {r : ℕ}, 1 ≤ r → c % 3 ≠ 0 →
        coprimeMean r (fun y => kirchhoffWeight c r y * Real.log (max (kirchhoffWeight c r y) 1)) ≤ C_orl)) ∧
    ((∀ {s : ℝ}, 1 < 3 * (1 - (2 : ℝ) ^ (-s)) ↔ sSingThreeHalves < s) ∧
     3 * (1 - (2 : ℝ) ^ (-sSingThreeHalves)) = 1 ∧
     (∀ (c : ℤ) (s : ℝ) (r : ℕ), 0 < s → 1 ≤ r → c % 3 ≠ 0 →
       (2 * (2 : ℝ) ^ s / (1 + (2 : ℝ) ^ s)) * (3 * (1 - (2 : ℝ) ^ (-s))) ^ (r - 1) ≤
         kirchhoffWeightParam c s r (mulModThreePow c r (3 ^ r - 1))) ∧
     (∀ (c : ℤ) (s : ℝ), sSingThreeHalves < s → c % 3 ≠ 0 → ∀ M : ℝ,
       ∃ r : ℕ, 1 ≤ r ∧ ∃ y ∈ coprimeClasses r, M ≤ kirchhoffWeightParam c s r y)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ _ _ hs hr f y => ⟨kirchhoffOpParam_eq_of_fibreAvg hr f y,
      fibreAvg_kirchhoffOpParam_eq hs hr f y⟩,
   fun _ _ _ hs hr hc f y => ⟨kirchhoffOpParam_iterate_r_eq_rank_one hs hr hc f y,
      kirchhoffWeightParam_fixed hs hr hc y,
      kirchhoffWeightParam_odd_c_conjugacy hr hc y,
      kirchhoffWeightParam_at_one _ _ y⟩,
   fun _ _ _ hs hr hc => ⟨coprimeMean_kirchhoffWeightParam hs hr hc,
      kirchhoffWeightParam_l2_pythagoras hs hc hr⟩,
   ⟨kirchhoffWeight_all_c_l2_poly_bound,
    fun {_} hp1 hp2 => kirchhoffWeight_all_c_lp_uniform_bound hp1 hp2,
    kirchhoffWeight_all_c_orlicz_llogl_uniform_bound⟩,
   ⟨fun {s} => (corner_growth_factor_gt_one_iff (s := s)).1,
    (corner_growth_factor_gt_one_iff (s := sSingThreeHalves)).2,
    fun _ _ _ hs hr hc => kirchhoffWeightParam_corner_geom_lower_all_c hs hr hc,
    fun _ _ hs hc M => kirchhoffWeightParam_unbounded_of_gt_log2_three_halves hs hc M⟩,
   ⟨false, rfl⟩⟩

end CollatzAnalytic.ParametricKirchhoffPhaseTransitionCore

-- APAF Bioinformatics | ParametricKirchhoffPhaseTransitionCore.lean | Approved | 2026-12-23
