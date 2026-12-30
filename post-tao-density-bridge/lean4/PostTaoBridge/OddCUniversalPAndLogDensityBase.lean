/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Nat.Log
import PostTaoBridge.OddCForwardLargeDeviationSlopeDichotomyCore
import PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityBase

/-!
# Odd-`p ≥ 5` Escape and Dyadic-Shell Dirichlet/Log-Density Base (`PT #313` Base)

Foundational analytic transfer and all-odd-`p ≥ 5` forward power-law escape lemmas supporting
`OddCUniversalPAndLogDensityCore` (`PT #313`). Zero `PT #298` imports, zero legacy hub imports,
zero `MeasureTheory`, zero `sorryAx`, zero `Lean.ofReduceBool`, and zero `maxHeartbeats`.
-/

namespace PostTaoBridge.OddCUniversalPAndLogDensityBase

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityBase

/-! ## 1. Elementary Sums, Convexity, and Dyadic-Shell Transfer -/

private lemma weighted_geom_sum_id (r : ℝ) (K : ℕ) :
    (1 - r) * (∑ m ∈ Finset.range K, (m : ℝ) * r ^ m) =
      (∑ m ∈ Finset.Icc 1 K, r ^ m) - (K : ℝ) * r ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1)]
    push_cast; rw [pow_succ]; ring

lemma geom_range_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ m ∈ Finset.range K, r ^ m ≤ 1 / (1 - r) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [geom_sum_mul r K, pow_nonneg hr0 K]

lemma weighted_geom_range_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ m ∈ Finset.range K, (m : ℝ) * r ^ m ≤ r / (1 - r) ^ 2 := by
  have hd : 0 < 1 - r := by linarith
  have hicc : ∑ m ∈ Finset.Icc 1 K, r ^ m ≤ r / (1 - r) := geom_Icc_sum_le hr0 hr1
  have hK : (0 : ℝ) ≤ (K : ℝ) * r ^ K := by positivity
  rw [le_div_iff₀ (sq_pos_of_pos hd)]
  have hmul : (1 - r) * (∑ m ∈ Finset.range K, (m : ℝ) * r ^ m) ≤ r / (1 - r) := by
    linarith [weighted_geom_sum_id r K]
  have hmul2 := mul_le_mul_of_nonneg_right hmul hd.le
  rw [div_mul_cancel₀ _ hd.ne'] at hmul2
  linarith

lemma linear_geom_range_sum_le {C0 C1 r : ℝ} (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ m ∈ Finset.range K, (C0 + C1 * (m : ℝ)) * r ^ m ≤
      C0 / (1 - r) + C1 * r / (1 - r) ^ 2 := by
  have hsplit : ∑ m ∈ Finset.range K, (C0 + C1 * (m : ℝ)) * r ^ m =
      C0 * (∑ m ∈ Finset.range K, r ^ m) + C1 * (∑ m ∈ Finset.range K, (m : ℝ) * r ^ m) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [hsplit]
  have h1 := mul_le_mul_of_nonneg_left (geom_range_sum_le_inv hr0 hr1 K) hC0
  have h2 := mul_le_mul_of_nonneg_left (weighted_geom_range_sum_le hr0 hr1 K) hC1
  linarith [show C0 * (1 / (1 - r)) = C0 / (1 - r) by ring,
    show C1 * (r / (1 - r) ^ 2) = C1 * r / (1 - r) ^ 2 by ring]

/-- Convexity bound `2^(-δ) ≤ 1 - δ / 2` for `δ ∈ [0, 1]`. -/
lemma two_rpow_neg_le_one_sub_half {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (2 : ℝ) ^ (-δ) ≤ 1 - δ / 2 := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-Real.log 2))
    (by linarith : 0 ≤ 1 - δ) hδ0 (by ring : (1 - δ) + δ = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
    Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hconv
  have hlhs : (2 : ℝ) ^ (-δ) = Real.exp (δ * -Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  rw [hlhs]; linarith

/-- Elementary lower bound `dirichletNorm σ N ≥ N^(1 - σ)` for `σ ≥ 0` and `N ≥ 1`. -/
lemma dirichletNorm_ge_rpow {σ : ℝ} (hσ0 : 0 ≤ σ) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ (1 - σ) ≤ dirichletNorm σ N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hterm : ∀ n ∈ Finset.Ico 1 (N + 1), (N : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-σ) := fun n hn => by
    have ⟨hn1, hnN⟩ := Finset.mem_Ico.mp hn
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn1)
      (by exact_mod_cast Nat.lt_succ_iff.mp hnN) (by linarith)
  have hsum : (N : ℝ) * (N : ℝ) ^ (-σ) ≤ dirichletNorm σ N := by
    simpa [dirichletNorm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] using
      Finset.sum_le_sum hterm
  have hpow : (N : ℝ) * (N : ℝ) ^ (-σ) = (N : ℝ) ^ (1 - σ) := by
    have h1 : (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-σ) = (N : ℝ) ^ (1 - σ) := by
      rw [← Real.rpow_add hNpos, sub_eq_add_neg]
    simpa [Real.rpow_one] using h1
  exact hpow ▸ hsum

/-- Elementary harmonic lower bound `logNorm N ≥ Real.log (N + 1)`. -/
lemma logNorm_ge_log_succ (N : ℕ) :
    Real.log ((N + 1 : ℕ) : ℝ) ≤ logNorm N := by
  induction N with
  | zero => simp [logNorm]
  | succ N ih =>
    have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hN2 : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
    have hstep : Real.log (((N + 2 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) ≤
        1 / ((N + 1 : ℕ) : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hN2 hN1)
      have heq : ((N + 2 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 = 1 / ((N + 1 : ℕ) : ℝ) := by
        field_simp [hN1.ne']; push_cast; ring
      linarith
    rw [Real.log_div hN2.ne' hN1.ne'] at hstep
    have hnorm : logNorm (N + 1) = logNorm N + 1 / ((N + 1 : ℕ) : ℝ) := by
      rw [← dirichletNorm_eq_logNorm, ← dirichletNorm_eq_logNorm]
      unfold dirichletNorm
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ N + 1), Real.rpow_neg_one, one_div]
    rw [hnorm]; linarith

private lemma dirichletWeight_le_shell_sum {E : Set ℕ} {C0 C1 δ σ : ℝ} (hσ0 : 0 ≤ σ)
    (hshell : ∀ M : ℕ, dyadicShellDensity E M ≤ (C0 + C1 * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * δ))
    {N : ℕ} (_hN : 1 ≤ N) :
    dirichletWeight E σ N ≤
      ∑ m ∈ Finset.range (Nat.log 2 N + 1),
        (C0 + C1 * (m : ℝ)) * ((2 : ℝ) ^ (1 - σ - δ)) ^ m := by
  have hN_le : N ≤ 2 ^ (Nat.log 2 N + 1) - 1 :=
    Nat.le_sub_one_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N)
  calc dirichletWeight E σ N
      ≤ dirichletWeight E σ (2 ^ (Nat.log 2 N + 1) - 1) := dirichletWeight_mono E σ hN_le
    _ = ∑ m ∈ Finset.range (Nat.log 2 N + 1), ∑ n ∈ dyadicShell E m, (n : ℝ) ^ (-σ) :=
        dirichletWeight_two_pow_sub_one_eq E σ (Nat.log 2 N + 1)
    _ ≤ ∑ m ∈ Finset.range (Nat.log 2 N + 1),
          (C0 + C1 * (m : ℝ)) * ((2 : ℝ) ^ (1 - σ - δ)) ^ m :=
        Finset.sum_le_sum fun m _ => by
          have h1 := (dirichlet_shell_weight_bounds E hσ0 m).2
          have h2 := mul_le_mul_of_nonneg_left (hshell m)
            (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 - σ) * (m : ℝ)))
          refine le_trans h1 (le_trans h2 (le_of_eq ?_))
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - σ - δ)) m,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          calc (2 : ℝ) ^ ((1 - σ) * (m : ℝ)) * ((C0 + C1 * (m : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) * δ))
              = (C0 + C1 * (m : ℝ)) * ((2 : ℝ) ^ ((1 - σ) * (m : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) * δ)) := by ring
            _ = (C0 + C1 * (m : ℝ)) * (2 : ℝ) ^ ((1 - σ - δ) * (m : ℝ)) := by
                  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 2; ring

private lemma tendsto_natLog_mul_rpow_neg {δ : ℝ} (hδ0 : 0 < δ) :
    Tendsto (fun N : ℕ => (Nat.log 2 N : ℝ) * (N : ℝ) ^ (-δ)) atTop (nhds 0) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x ^ δ) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hδ0).tendsto_div_nhds_zero
  have hcomp : Tendsto (fun N : ℕ => (Real.log 2)⁻¹ * (Real.log (N : ℝ) / (N : ℝ) ^ δ))
      atTop (nhds 0) := by
    simpa [mul_zero] using (hlog.comp tendsto_natCast_atTop_atTop).const_mul (Real.log 2)⁻¹
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hcomp
  refine (eventually_ge_atTop 1).mono fun N hN => ?_
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    simpa [Real.log_pow] using Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ N)
  rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ N)]
  calc (Nat.log 2 N : ℝ) * ((N : ℝ) ^ δ)⁻¹
      ≤ (Real.log (N : ℝ) / Real.log 2) * ((N : ℝ) ^ δ)⁻¹ := by gcongr
    _ = (Real.log 2)⁻¹ * (Real.log (N : ℝ) / (N : ℝ) ^ δ) := by ring

/-- Explicit Dirichlet density bounds across `σ < 1 - δ`, `σ = 1 - δ`, and `1 - δ < σ < 1`. -/
theorem dirichletDensityAt_three_regimes_of_dyadic_shell_decay
    {E : Set ℕ} {C0 C1 δ : ℝ} (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hδ0 : 0 < δ)
    (hshell : ∀ M : ℕ, dyadicShellDensity E M ≤ (C0 + C1 * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * δ)) :
    (∀ σ : ℝ, 0 ≤ σ → σ < 1 - δ → ∀ N : ℕ, 1 ≤ N →
      let r := (2 : ℝ) ^ (1 - σ - δ)
      dirichletDensityAt E σ N ≤
        (r / (r - 1)) * (C0 + C1 * (Nat.log 2 N : ℝ)) * (N : ℝ) ^ (-δ)) ∧
    (∀ N : ℕ, 1 ≤ N → 0 ≤ 1 - δ →
      dirichletDensityAt E (1 - δ) N ≤
        ((Nat.log 2 N + 1 : ℕ) : ℝ) * (C0 + C1 * (Nat.log 2 N : ℝ)) * (N : ℝ) ^ (-δ)) ∧
    (∀ σ : ℝ, 0 ≤ σ → 1 - δ < σ → σ < 1 → ∀ N : ℕ, 1 ≤ N →
      let r := (2 : ℝ) ^ (1 - σ - δ)
      dirichletDensityAt E σ N ≤
        (C0 / (1 - r) + C1 * r / (1 - r) ^ 2) * (N : ℝ) ^ (-(1 - σ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro σ hσ0 hσlt N hN r
    have hexp : 0 < 1 - σ - δ := by linarith
    have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) hexp
    have hL_sum : ∑ m ∈ Finset.range (Nat.log 2 N + 1), (C0 + C1 * (m : ℝ)) * r ^ m ≤
        (C0 + C1 * (Nat.log 2 N : ℝ)) * (r ^ (Nat.log 2 N + 1) / (r - 1)) := by
      have h1 : ∑ m ∈ Finset.range (Nat.log 2 N + 1), (C0 + C1 * (m : ℝ)) * r ^ m ≤
          (C0 + C1 * (Nat.log 2 N : ℝ)) * ∑ m ∈ Finset.range (Nat.log 2 N + 1), r ^ m := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m hm => ?_
        have hml : (m : ℝ) ≤ (Nat.log 2 N : ℝ) := by
          exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        exact mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hml hC1])
          (by positivity)
      have h2 : ∑ m ∈ Finset.range (Nat.log 2 N + 1), r ^ m ≤
          r ^ (Nat.log 2 N + 1) / (r - 1) := by
        rw [geom_sum_eq hr1.ne']; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hrpow : r ^ Nat.log 2 N ≤ (N : ℝ) ^ (1 - σ - δ) := by
      have h2L : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      calc r ^ Nat.log 2 N = ((2 : ℝ) ^ Nat.log 2 N) ^ (1 - σ - δ) := by
            rw [← Real.rpow_natCast r, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; ring
        _ ≤ (N : ℝ) ^ (1 - σ - δ) := Real.rpow_le_rpow (by positivity) h2L hexp.le
    have hnum : dirichletWeight E σ N ≤
        (r / (r - 1)) * (C0 + C1 * (Nat.log 2 N : ℝ)) * (N : ℝ) ^ (1 - σ - δ) := by
      have h0 := dirichletWeight_le_shell_sum hσ0 hshell hN
      calc dirichletWeight E σ N
          ≤ (C0 + C1 * (Nat.log 2 N : ℝ)) * (r * r ^ Nat.log 2 N / (r - 1)) := by
              rw [← pow_succ']; exact le_trans h0 hL_sum
        _ = (r / (r - 1)) * (C0 + C1 * (Nat.log 2 N : ℝ)) * r ^ Nat.log 2 N := by ring
        _ ≤ (r / (r - 1)) * (C0 + C1 * (Nat.log 2 N : ℝ)) * (N : ℝ) ^ (1 - σ - δ) := by
              gcongr
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    unfold dirichletDensityAt
    calc dirichletWeight E σ N / dirichletNorm σ N
        ≤ ((r / (r - 1)) * (C0 + C1 * (Nat.log 2 N : ℝ)) * (N : ℝ) ^ (1 - σ - δ)) /
            (N : ℝ) ^ (1 - σ) :=
          div_le_div₀ (by positivity) hnum (by positivity) (dirichletNorm_ge_rpow hσ0 hN)
      _ = (r / (r - 1)) * (C0 + C1 * (Nat.log 2 N : ℝ)) * (N : ℝ) ^ (-δ) := by
          rw [mul_div_assoc, ← Real.rpow_sub hNpos]; congr 2; ring
  · intro N hN hσ0
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hnum : dirichletWeight E (1 - δ) N ≤
        ((Nat.log 2 N + 1 : ℕ) : ℝ) * (C0 + C1 * (Nat.log 2 N : ℝ)) := by
      have h0 := dirichletWeight_le_shell_sum hσ0 hshell hN
      simp only [show 1 - (1 - δ) - δ = 0 by ring, Real.rpow_zero, one_pow, mul_one] at h0
      refine le_trans h0 ?_
      calc ∑ m ∈ Finset.range (Nat.log 2 N + 1), (C0 + C1 * (m : ℝ))
          ≤ ∑ _m ∈ Finset.range (Nat.log 2 N + 1), (C0 + C1 * (Nat.log 2 N : ℝ)) :=
            Finset.sum_le_sum fun m hm => by
              have hml : (m : ℝ) ≤ (Nat.log 2 N : ℝ) := by
                exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
              linarith [mul_le_mul_of_nonneg_left hml hC1]
        _ = ((Nat.log 2 N + 1 : ℕ) : ℝ) * (C0 + C1 * (Nat.log 2 N : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    unfold dirichletDensityAt
    calc dirichletWeight E (1 - δ) N / dirichletNorm (1 - δ) N
        ≤ (((Nat.log 2 N + 1 : ℕ) : ℝ) * (C0 + C1 * (Nat.log 2 N : ℝ))) /
            (N : ℝ) ^ (1 - (1 - δ)) :=
          div_le_div₀ (by positivity) hnum (by positivity) (dirichletNorm_ge_rpow hσ0 hN)
      _ = ((Nat.log 2 N + 1 : ℕ) : ℝ) * (C0 + C1 * (Nat.log 2 N : ℝ)) * (N : ℝ) ^ (-δ) := by
          rw [show 1 - (1 - δ) = δ by ring, div_eq_mul_inv, Real.rpow_neg hNpos.le]
  · intro σ hσ0 hσgt _hσ1 N hN r
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hnum := le_trans (dirichletWeight_le_shell_sum hσ0 hshell hN)
      (linear_geom_range_sum_le hC0 hC1 (by positivity) hr1 (Nat.log 2 N + 1))
    unfold dirichletDensityAt
    calc dirichletWeight E σ N / dirichletNorm σ N
        ≤ (C0 / (1 - r) + C1 * r / (1 - r) ^ 2) / (N : ℝ) ^ (1 - σ) :=
          div_le_div₀ (add_nonneg (div_nonneg hC0 (by linarith))
            (div_nonneg (by positivity) (sq_nonneg _))) hnum (by positivity)
            (dirichletNorm_ge_rpow hσ0 hN)
      _ = (C0 / (1 - r) + C1 * r / (1 - r) ^ 2) * (N : ℝ) ^ (-(1 - σ)) := by
          rw [div_eq_mul_inv, Real.rpow_neg hNpos.le]

/-- General dyadic-shell transfer: convergent reciprocal sum (`σ = 1`), explicit
`O(1 / log(N + 1))` Tao logarithmic density, and density-`1` for every `σ ∈ [0, 1)`. -/
theorem dirichlet_and_reciprocal_sum_of_dyadic_shell_decay
    {E : Set ℕ} {C0 C1 δ : ℝ} (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hshell : ∀ M : ℕ, dyadicShellDensity E M ≤ (C0 + C1 * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * δ)) :
    Summable (fun x : ℕ => if x ∈ E then (x : ℝ)⁻¹ else 0) ∧
    (∑' x : ℕ, if x ∈ E then (x : ℝ)⁻¹ else 0) ≤ C0 * (2 / δ) + C1 * (2 / δ) ^ 2 ∧
    (∀ N : ℕ, 2 ≤ N →
      logDensityAt E N ≤ (C0 * (2 / δ) + C1 * (2 / δ) ^ 2) / Real.log ((N + 1 : ℕ) : ℝ)) ∧
    (∀ σ : ℝ, 0 ≤ σ → σ < 1 → Tendsto (fun N : ℕ => dirichletDensityAt Eᶜ σ N) atTop (nhds 1)) := by
  set Ch := C0 * (2 / δ) + C1 * (2 / δ) ^ 2
  set r := (2 : ℝ) ^ (-δ)
  have hr0 : 0 ≤ r := by positivity
  have h1r_lb : δ / 2 ≤ 1 - r := by linarith [two_rpow_neg_le_one_sub_half hδ0.le hδ1]
  have hr1 : r < 1 := by linarith
  have hinv_le : 1 / (1 - r) ≤ 2 / δ := by rw [div_le_div_iff₀ (by linarith) hδ0]; linarith
  have hCh_ge : C0 / (1 - r) + C1 * r / (1 - r) ^ 2 ≤ Ch := by
    have h1 : C0 / (1 - r) ≤ C0 * (2 / δ) := by
      rw [div_eq_mul_inv, ← one_div]; exact mul_le_mul_of_nonneg_left hinv_le hC0
    have h2 : C1 * r / (1 - r) ^ 2 ≤ C1 * (2 / δ) ^ 2 := by
      have hsq : 1 / (1 - r) ^ 2 ≤ (2 / δ) ^ 2 := by
        rw [← one_div_pow]; exact pow_le_pow_left₀ (by positivity) hinv_le 2
      have hrc : C1 * r ≤ C1 := mul_le_of_le_one_right hC1 hr1.le
      calc C1 * r / (1 - r) ^ 2 = (C1 * r) * (1 / (1 - r) ^ 2) := by ring
        _ ≤ C1 * (2 / δ) ^ 2 := mul_le_mul hrc hsq (by positivity) hC1
    linarith
  have hdw_le : ∀ N : ℕ, 1 ≤ N → dirichletWeight E 1 N ≤ Ch := fun N hN => by
    have h0 := dirichletWeight_le_shell_sum (σ := 1) (by norm_num) hshell hN
    simp only [sub_self, zero_sub] at h0
    exact le_trans h0 (le_trans (linear_geom_range_sum_le hC0 hC1 hr0 hr1 (Nat.log 2 N + 1)) hCh_ge)
  have hpartial : ∀ K : ℕ, ∑ x ∈ Finset.range K, (if x ∈ E then (x : ℝ)⁻¹ else 0) ≤ Ch := fun K => by
    cases K with
    | zero => simp; positivity
    | succ N =>
      cases N with
      | zero => simp; positivity
      | succ M =>
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < M + 2)]
        have h := hdw_le (M + 1) (by omega)
        unfold dirichletWeight at h
        simp only [Nat.cast_zero, inv_zero, ite_self, zero_add]
        exact le_trans (le_of_eq (Finset.sum_congr rfl fun _ _ => by simp [Real.rpow_neg_one])) h
  have hsum : Summable (fun x : ℕ => if x ∈ E then (x : ℝ)⁻¹ else 0) :=
    summable_of_sum_range_le (fun _ => by split_ifs <;> positivity) hpartial
  have htsum : (∑' x : ℕ, if x ∈ E then (x : ℝ)⁻¹ else 0) ≤ Ch :=
    Real.tsum_le_of_sum_range_le (fun _ => by split_ifs <;> positivity) hpartial
  have hlog_bd : ∀ N : ℕ, 2 ≤ N → logDensityAt E N ≤ Ch / Real.log ((N + 1 : ℕ) : ℝ) :=
    fun N hN => by
      have hlog_pos : 0 < Real.log ((N + 1 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < N + 1))
      rw [← dirichletDensityAt_one_eq_logDensityAt, dirichletDensityAt, dirichletNorm_eq_logNorm]
      exact div_le_div₀ (by positivity) (hdw_le N (by omega)) hlog_pos (logNorm_ge_log_succ N)
  have htend_reg := dirichletDensityAt_three_regimes_of_dyadic_shell_decay hC0 hC1 hδ0 hshell
  have hE_zero : ∀ σ : ℝ, 0 ≤ σ → σ < 1 → Tendsto (fun N : ℕ => dirichletDensityAt E σ N) atTop (nhds 0) :=
    fun σ hσ0 hσ1 => by
      have hnn : ∀ᶠ N : ℕ in atTop, 0 ≤ dirichletDensityAt E σ N :=
        Eventually.of_forall fun N => (dirichletDensityAt_bounds E σ N).1
      rcases lt_trichotomy σ (1 - δ) with hlt | heq | hgt
      · set rs := (2 : ℝ) ^ (1 - σ - δ)
        have hup : Tendsto (fun N : ℕ => (rs / (rs - 1)) *
            (C0 * (N : ℝ) ^ (-δ) + C1 * ((Nat.log 2 N : ℝ) * (N : ℝ) ^ (-δ)))) atTop (nhds 0) := by
          have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-δ)) atTop (nhds 0) :=
            (tendsto_rpow_neg_atTop hδ0).comp tendsto_natCast_atTop_atTop
          simpa using ((h1.const_mul C0).add ((tendsto_natLog_mul_rpow_neg hδ0).const_mul C1)).const_mul
            (rs / (rs - 1))
        refine squeeze_zero' hnn ((eventually_ge_atTop 1).mono fun N hN => ?_) hup
        linarith [htend_reg.1 σ hσ0 hlt N hN]
      · subst heq
        have hup : Tendsto (fun N : ℕ => C0 * (N : ℝ) ^ (-δ) + (C0 + C1) * ((Nat.log 2 N : ℝ) * (N : ℝ) ^ (-δ)) +
            C1 * ((Nat.log 2 N : ℝ) * (Nat.log 2 N : ℝ) * (N : ℝ) ^ (-δ))) atTop (nhds 0) := by
          have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-δ)) atTop (nhds 0) :=
            (tendsto_rpow_neg_atTop hδ0).comp tendsto_natCast_atTop_atTop
          have h2 := tendsto_natLog_mul_rpow_neg hδ0
          have h3 : Tendsto (fun N : ℕ => (Nat.log 2 N : ℝ) * (Nat.log 2 N : ℝ) * (N : ℝ) ^ (-δ))
              atTop (nhds 0) := by
            have hhalf := tendsto_natLog_mul_rpow_neg (by linarith : 0 < δ / 2)
            have hm := hhalf.mul hhalf; simp only [mul_zero] at hm
            refine hm.congr' ((eventually_ge_atTop 1).mono fun N hN => ?_)
            have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
            calc (Nat.log 2 N : ℝ) * (N : ℝ) ^ (-(δ / 2)) * ((Nat.log 2 N : ℝ) * (N : ℝ) ^ (-(δ / 2)))
                = (Nat.log 2 N : ℝ) * (Nat.log 2 N : ℝ) * ((N : ℝ) ^ (-(δ / 2)) * (N : ℝ) ^ (-(δ / 2))) := by ring
              _ = (Nat.log 2 N : ℝ) * (Nat.log 2 N : ℝ) * (N : ℝ) ^ (-δ) := by
                    rw [← Real.rpow_add hNp]; congr 2; ring
          simpa using ((h1.const_mul C0).add (h2.const_mul (C0 + C1))).add (h3.const_mul C1)
        refine squeeze_zero' hnn ((eventually_ge_atTop 1).mono fun N hN => ?_) hup
        have hb := htend_reg.2.1 N hN hσ0; push_cast at hb; linarith
      · set rs := (2 : ℝ) ^ (1 - σ - δ)
        have hup : Tendsto (fun N : ℕ => (C0 / (1 - rs) + C1 * rs / (1 - rs) ^ 2) *
            (N : ℝ) ^ (-(1 - σ))) atTop (nhds 0) := by
          simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - σ)).comp
            tendsto_natCast_atTop_atTop).const_mul (C0 / (1 - rs) + C1 * rs / (1 - rs) ^ 2)
        refine squeeze_zero' hnn ((eventually_ge_atTop 1).mono fun N hN => ?_) hup
        exact htend_reg.2.2 σ hσ0 hgt hσ1 N hN
  refine ⟨hsum, htsum, hlog_bd, fun σ hσ0 hσ1 => ?_⟩
  have hc : Tendsto (fun N : ℕ => 1 - dirichletDensityAt E σ N) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (hE_zero σ hσ0 hσ1)
  exact hc.congr' ((eventually_ge_atTop 1).mono fun N hN => (dirichletDensityAt_complement E σ hN).symm)

/-! ## 2. All Odd `p ≥ 5` Forward Power-Law Escape & `p ≥ 9` Fast-Decay Corollary -/

/-- Excess forward-escape exponent `epsEscP p = (log_2 p - 9/4) / 3`. -/
noncomputable def epsEscP (p : ℕ) : ℝ :=
  (Real.log (p : ℝ) / Real.log 2 - 9 / 4) / 3

private lemma log2_nat_ub {N : ℕ} (hN : 1 ≤ N) :
    Real.log (N : ℝ) / Real.log 2 < (Nat.log 2 N : ℝ) + 1 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (div_lt_iff₀ hl2).mpr (by
    simpa [Real.log_pow] using Real.log_lt_log (by exact_mod_cast hN)
      (by exact_mod_cast Nat.lt_pow_succ_log_self (by omega) N :
        (N : ℝ) < (2 ^ (Nat.log 2 N + 1) : ℕ)))

private lemma exp2_log2_val {N : ℕ} (hN : 1 ≤ N) :
    (2 : ℝ) ^ (Real.log (N : ℝ) / Real.log 2) = (N : ℝ) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne', Real.exp_log (by exact_mod_cast hN)]

private lemma nat_mul_rpow_neg_eq {N : ℕ} (hN : 1 ≤ N) (d : ℝ) :
    (N : ℝ) * (N : ℝ) ^ (-d) = (N : ℝ) ^ (1 - d) := by
  have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1 : (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-d) = (N : ℝ) ^ (1 - d) := by
    rw [← Real.rpow_add hNp, sub_eq_add_neg]
  simpa [Real.rpow_one] using h1

private lemma exp2_neg_le_two_rpow {N : ℕ} {a b : ℝ} (hN : 1 ≤ N)
    (he : Real.log (N : ℝ) / Real.log 2 * (-b) + 1 ≥ -a) :
    (2 : ℝ) ^ (-a) ≤ 2 * (N : ℝ) ^ (-b) := by
  rw [← exp2_log2_val hN, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : (2 : ℝ) * (2 : ℝ) ^ (Real.log (N : ℝ) / Real.log 2 * (-b)) =
      (2 : ℝ) ^ (1 + Real.log (N : ℝ) / Real.log 2 * (-b)) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
  rw [h2]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

private lemma p_div_two_pow_gt_one {p : ℕ} (hp5 : 5 ≤ p) :
    (1 : ℝ) < (p : ℝ) / (2 : ℝ) ^ ((9 : ℝ) / 4) := by
  rw [one_lt_div (by positivity)]
  have h1 : ((2 : ℝ) ^ ((9 : ℝ) / 4)) ^ 4 = 512 := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)]; norm_num
  have h2 : (512 : ℝ) < (p : ℝ) ^ 4 := by
    have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    nlinarith [sq_nonneg ((p : ℝ) - 5)]
  have h3 := Real.rpow_lt_rpow (by positivity) (h1 ▸ h2) (by norm_num : (0 : ℝ) < 1 / 4)
  have hl : (((2 : ℝ) ^ ((9 : ℝ) / 4)) ^ 4) ^ ((1 : ℝ) / 4) = (2 : ℝ) ^ ((9 : ℝ) / 4) := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]; norm_num
  have hr : ((p : ℝ) ^ 4) ^ ((1 : ℝ) / 4) = (p : ℝ) := by
    rw [← Real.rpow_natCast (p : ℝ) 4, ← Real.rpow_mul (by positivity)]; norm_num
  linarith

lemma epsEscP_pos_and_strictMono :
    (∀ p : ℕ, 5 ≤ p → 0 < epsEscP p) ∧
    (∀ p q : ℕ, 1 ≤ p → p < q → epsEscP p < epsEscP q) ∧
    Tendsto (fun p : ℕ => epsEscP p) atTop atTop := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨fun p hp5 => ?_, fun p q hp hpq => ?_, ?_⟩
  · have h := Real.log_lt_log (by positivity) (p_div_two_pow_gt_one hp5)
    rw [Real.log_one, Real.log_div (by positivity) (by positivity),
      Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h
    unfold epsEscP; have : 9 / 4 < Real.log (p : ℝ) / Real.log 2 := (lt_div_iff₀ hl2).mpr (by linarith)
    linarith
  · unfold epsEscP
    have hlog := Real.log_lt_log (show (0 : ℝ) < (p : ℝ) by exact_mod_cast (by omega : 0 < p))
      (show (p : ℝ) < (q : ℝ) by exact_mod_cast hpq)
    linarith [div_lt_div_of_pos_right hlog hl2]
  · have ht : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact ((ht.atTop_div_const hl2).atTop_add tendsto_const_nhds).atTop_div_const (by norm_num)

/-- Forward power-law escape for all odd `p ≥ 5` and odd `c ≥ 1` on `k = Nat.log 2 N / 3`. -/
theorem all_odd_p_forward_escape_power_law {p c N : ℕ}
    (hp_odd : p % 2 = 1) (hp5 : 5 ≤ p) (hc_odd : c % 2 = 1) (_hc_pos : 1 ≤ c) (hN : 16 ≤ N) :
    let k := Nat.log 2 N / 3
    (((Finset.Icc 1 N).filter (fun x : ℕ => x % 2 = 1 ∧
        ((syrOddStepP p c)^[k] x : ℝ) ≤ (2 / (p : ℝ)) * (x : ℝ) * (N : ℝ) ^ epsEscP p)).card : ℝ) ≤
      2 * (N : ℝ) ^ ((191 : ℝ) / 192) := by
  intro k
  have hL4 : 4 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 4 ≤ N)
  have hk1 : 1 ≤ k := by omega
  set S0 := (9 * k + 3) / 4 with hS0_def
  have hpow : 2 ^ S0 ≤ N :=
    le_trans (Nat.pow_le_pow_right (by omega) (by omega : S0 ≤ Nat.log 2 N))
      (Nat.pow_log_le_self 2 (by omega))
  have hk_lb : Real.log (N : ℝ) / Real.log 2 / 3 - 1 < (k : ℝ) := by
    have h1 : (Nat.log 2 N : ℝ) + 1 ≤ 3 * (k : ℝ) + 3 := by
      exact_mod_cast (show Nat.log 2 N + 1 ≤ 3 * k + 3 by omega)
    linarith [log2_nat_ub (by omega : 1 ≤ N)]
  have hsub : (Finset.Icc 1 N).filter (fun x : ℕ => x % 2 = 1 ∧
      ((syrOddStepP p c)^[k] x : ℝ) ≤ (2 / (p : ℝ)) * (x : ℝ) * (N : ℝ) ^ epsEscP p) ⊆
      (Finset.Icc 1 N).filter (fun x : ℕ => x % 2 = 1 ∧ S0 ≤ syrValSumP p c x k) := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    refine ⟨hx.1, hx.2.1, ?_⟩; by_contra hlt
    have haff : (2 : ℝ) ^ syrValSumP p c x k * ((syrOddStepP p c)^[k] x : ℝ) =
        (p : ℝ) ^ k * x + syrTupleCP p c x k := by
      exact_mod_cast syr_affine_identity_general_p p c k x hp_odd hc_odd hx.2.1
    have hCpos : 0 < syrTupleCP p c x k := by
      obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [hk']; simp only [syrTupleCP]
      exact Nat.add_pos_right _ (Nat.mul_pos (by omega) (by positivity))
    have h2S : (2 : ℝ) ^ syrValSumP p c x k ≤ (2 : ℝ) ^ ((9 : ℝ) / 4 * (k : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ)]; refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : (4 : ℝ) * (syrValSumP p c x k : ℝ) ≤ 9 * (k : ℝ) := by
        exact_mod_cast (show 4 * syrValSumP p c x k ≤ 9 * k by omega)
      linarith
    have hbase_gt := p_div_two_pow_gt_one hp5
    have hbase_pow : ((p : ℝ) / (2 : ℝ) ^ ((9 : ℝ) / 4)) ^ (Real.log (N : ℝ) / Real.log 2 / 3 - 1) ≤
        ((p : ℝ) / (2 : ℝ) ^ ((9 : ℝ) / 4)) ^ k := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hbase_gt.le hk_lb.le
    have hlhs_eq : ((p : ℝ) / (2 : ℝ) ^ ((9 : ℝ) / 4)) ^ (Real.log (N : ℝ) / Real.log 2 / 3) =
        (N : ℝ) ^ epsEscP p := by
      rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (p : ℝ) / (2 : ℝ) ^ ((9 : ℝ) / 4)),
        Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < N) : (0 : ℝ) < N),
        Real.log_div (by positivity) (by positivity), Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      congr 1; unfold epsEscP; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    have hlb : (2 / (p : ℝ)) * (N : ℝ) ^ epsEscP p ≤ (p : ℝ) ^ k / (2 : ℝ) ^ ((9 : ℝ) / 4 * (k : ℝ)) := by
      have h294 : (2 : ℝ) ≤ (2 : ℝ) ^ ((9 : ℝ) / 4) := by
        have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 9 / 4)
        simpa [Real.rpow_one] using h
      have hstep : (2 / (p : ℝ)) * (N : ℝ) ^ epsEscP p ≤
          ((2 : ℝ) ^ ((9 : ℝ) / 4) / (p : ℝ)) * (N : ℝ) ^ epsEscP p := by gcongr
      have heq1 : ((2 : ℝ) ^ ((9 : ℝ) / 4) / (p : ℝ)) * (N : ℝ) ^ epsEscP p =
          ((p : ℝ) / (2 : ℝ) ^ ((9 : ℝ) / 4)) ^ (Real.log (N : ℝ) / Real.log 2 / 3 - 1) := by
        rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_neg_one, inv_div, hlhs_eq]; ring
      have heq2 : ((p : ℝ) / (2 : ℝ) ^ ((9 : ℝ) / 4)) ^ k =
          (p : ℝ) ^ k / (2 : ℝ) ^ ((9 : ℝ) / 4 * (k : ℝ)) := by
        rw [div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((9 : ℝ) / 4)) k, ← Real.rpow_mul (by norm_num)]
      linarith
    have hmul : (2 : ℝ) ^ syrValSumP p c x k * ((syrOddStepP p c)^[k] x : ℝ) ≤
        (p : ℝ) ^ k * (x : ℝ) := by
      have h1 := mul_le_mul h2S hx.2.2 (by positivity) (by positivity)
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((9 : ℝ) / 4 * (k : ℝ)))).mp hlb
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (x : ℝ))
      linarith
    linarith [show (0 : ℝ) < (syrTupleCP p c x k : ℝ) by exact_mod_cast hCpos]
  have htail := finite_N_prefix_stopping_upper_tail p c k S0 N hp_odd hc_odd hk1 (by omega) hpow
  have hS0_low : (9 : ℝ) / 4 * (k : ℝ) - 1 ≤ ((S0 - 1 : ℕ) : ℝ) := by
    have : 9 * (k : ℝ) ≤ 4 * (S0 : ℝ) := by exact_mod_cast (show 9 * k ≤ 4 * S0 by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ S0), Nat.cast_one]; linarith
  have hbase_le : ((9 : ℝ) / 10) ^ (S0 - 1) ≤
      ((10 : ℝ) / 9) * ((9 : ℝ) / 10) ^ ((9 : ℝ) / 4 * (k : ℝ)) := by
    rw [← Real.rpow_natCast ((9 : ℝ) / 10)]
    have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 9 / 10) (by norm_num) hS0_low
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg_one] at h
    norm_num at h; simpa [mul_comm] using h
  have hprod : ((9 : ℝ) / 10) ^ ((9 : ℝ) / 4 * (k : ℝ)) * ((5 : ℝ) / 4) ^ k ≤
      (2 : ℝ) ^ (-((k : ℝ) / 64)) := by
    have hr := Real.rpow_le_rpow (by positivity)
      (by norm_num : (((9 : ℝ) / 10) ^ 9 * ((5 : ℝ) / 4) ^ 4) ^ 16 ≤ (2 : ℝ) ^ (-(1 : ℝ)))
      (by positivity : (0 : ℝ) ≤ (k : ℝ) / 64)
    rw [← Real.rpow_natCast _ 16, ← Real.rpow_mul (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast ((9 : ℝ) / 10) 9, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((5 : ℝ) / 4) 4, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num)] at hr
    push_cast at hr
    rw [show (9 : ℝ) * (16 * ((k : ℝ) / 64)) = (9 : ℝ) / 4 * (k : ℝ) by ring,
      show (4 : ℝ) * (16 * ((k : ℝ) / 64)) = (k : ℝ) by ring, Real.rpow_natCast] at hr
    simpa [neg_mul, one_mul] using hr
  have hch_div : (∑ j ∈ Finset.range k, (Nat.choose (S0 - 1) j : ℝ)) / (2 : ℝ) ^ (S0 - 1) ≤
      (2 : ℝ) ^ (-((k : ℝ) / 64)) := by
    have hb := div_le_div_of_nonneg_right
      (binomial_lower_chernoff (S0 - 1) k (s := (4 : ℝ) / 5) (by norm_num) (by norm_num))
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (S0 - 1))
    have heq : (1 + (4 : ℝ) / 5) ^ (S0 - 1) * ((4 : ℝ) / 5) / ((4 : ℝ) / 5) ^ k / (2 : ℝ) ^ (S0 - 1) =
        (4 : ℝ) / 5 * ((9 : ℝ) / 10) ^ (S0 - 1) * ((5 : ℝ) / 4) ^ k := by
      have h1 : ((9 : ℝ) / 10) ^ (S0 - 1) = (1 + (4 : ℝ) / 5) ^ (S0 - 1) / (2 : ℝ) ^ (S0 - 1) := by
        rw [← div_pow]; norm_num
      have h2 : ((5 : ℝ) / 4) ^ k = (((4 : ℝ) / 5) ^ k)⁻¹ := by rw [← inv_pow]; norm_num
      rw [h1, h2]; ring
    rw [heq] at hb
    exact le_trans hb (by
      nlinarith [hbase_le, hprod, show (0 : ℝ) ≤ ((5 : ℝ) / 4) ^ k by positivity,
        show (0 : ℝ) ≤ (2 : ℝ) ^ (-((k : ℝ) / 64)) by positivity])
  have hN_ub : (2 : ℝ) ^ (-((k : ℝ) / 64)) ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 192) := by
    simpa [neg_div] using exp2_neg_le_two_rpow (by omega : 1 ≤ N) (a := (k : ℝ) / 64)
      (b := 1 / 192) (by linarith)
  calc _ ≤ (N : ℝ) * (2 : ℝ) ^ (-((k : ℝ) / 64)) := by
          refine le_trans (by exact_mod_cast Finset.card_le_card hsub) (le_trans htail ?_)
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hch_div (Nat.cast_nonneg _)
    _ ≤ (N : ℝ) * (2 * (N : ℝ) ^ (-(1 : ℝ) / 192)) := by gcongr
    _ = 2 * ((N : ℝ) * (N : ℝ) ^ (-(1 / 192 : ℝ))) := by ring
    _ = 2 * (N : ℝ) ^ ((191 : ℝ) / 192) := by rw [nat_mul_rpow_neg_eq (by omega)]; norm_num

/-- Fast-decay `N^(12/13)` forward escape corollary for all odd `p ≥ 9` (`N ≥ 16`). -/
theorem all_odd_p_ge9_escape_fast_decay {p c N : ℕ}
    (hp_odd : p % 2 = 1) (hp9 : 9 ≤ p) (hc_odd : c % 2 = 1) (_hc_pos : 1 ≤ c) (hN : 16 ≤ N) :
    let k := Nat.log 2 N / 3
    (((Finset.Icc 1 N).filter (fun x : ℕ => x % 2 = 1 ∧
        ((syrOddStepP p c)^[k] x : ℝ) ≤
          (1 / (p : ℝ)) * (x : ℝ) * (N : ℝ) ^ ((Real.log (p : ℝ) / Real.log 2 - 3) / 3))).card : ℝ) ≤
      (N : ℝ) ^ ((12 : ℝ) / 13) := by
  intro k
  set L := Nat.log 2 N with hL_def
  have hL4 : 4 ≤ L := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 4 ≤ N)
  have hk1 : 1 ≤ k := by omega
  have hpow : 2 ^ L ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hk_lb : Real.log (N : ℝ) / Real.log 2 / 3 - 1 < (k : ℝ) := by
    have h1 : (L : ℝ) + 1 ≤ 3 * (k : ℝ) + 3 := by exact_mod_cast (show L + 1 ≤ 3 * k + 3 by omega)
    linarith [log2_nat_ub (by omega : 1 ≤ N)]
  have hsub : (Finset.Icc 1 N).filter (fun x : ℕ => x % 2 = 1 ∧
      ((syrOddStepP p c)^[k] x : ℝ) ≤
        (1 / (p : ℝ)) * (x : ℝ) * (N : ℝ) ^ ((Real.log (p : ℝ) / Real.log 2 - 3) / 3)) ⊆
      (Finset.Icc 1 N).filter (fun x : ℕ => x % 2 = 1 ∧ L ≤ syrValSumP p c x k) := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    refine ⟨hx.1, hx.2.1, ?_⟩; by_contra hlt
    have haff : (2 : ℝ) ^ syrValSumP p c x k * ((syrOddStepP p c)^[k] x : ℝ) =
        (p : ℝ) ^ k * x + syrTupleCP p c x k := by
      exact_mod_cast syr_affine_identity_general_p p c k x hp_odd hc_odd hx.2.1
    have hCpos : 0 < syrTupleCP p c x k := by
      obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [hk']; simp only [syrTupleCP]
      exact Nat.add_pos_right _ (Nat.mul_pos (by omega) (by positivity))
    have h2S : (2 : ℝ) ^ syrValSumP p c x k ≤ (N : ℝ) := by
      exact_mod_cast le_trans (Nat.pow_le_pow_right (by omega) (by omega : syrValSumP p c x k ≤ L)) hpow
    have hpk_lb : (1 / (p : ℝ)) * (N : ℝ) ^ (Real.log (p : ℝ) / Real.log 2 / 3) ≤ (p : ℝ) ^ k := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
      have h1 := Real.rpow_le_rpow_of_exponent_le hp1 hk_lb.le
      rw [Real.rpow_natCast, sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_neg_one] at h1
      have hpeq : (p : ℝ) ^ (Real.log (N : ℝ) / Real.log 2 / 3) =
          (N : ℝ) ^ (Real.log (p : ℝ) / Real.log 2 / 3) := by
        rw [Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < p)),
          Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < N))]; congr 1; ring
      rw [hpeq] at h1
      have : (p : ℝ)⁻¹ * (N : ℝ) ^ (Real.log (p : ℝ) / Real.log 2 / 3) =
          (1 / (p : ℝ)) * (N : ℝ) ^ (Real.log (p : ℝ) / Real.log 2 / 3) := by ring
      linarith
    have hpow_eq : (N : ℝ) * (N : ℝ) ^ ((Real.log (p : ℝ) / Real.log 2 - 3) / 3) =
        (N : ℝ) ^ (Real.log (p : ℝ) / Real.log 2 / 3) := by
      have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have h1 : (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ((Real.log (p : ℝ) / Real.log 2 - 3) / 3) =
          (N : ℝ) ^ (Real.log (p : ℝ) / Real.log 2 / 3) := by
        rw [← Real.rpow_add hNp]; congr 1; ring
      simpa [Real.rpow_one] using h1
    have hm1 := mul_le_mul h2S hx.2.2 (by positivity) (by positivity)
    have hm2 := mul_le_mul_of_nonneg_right hpk_lb (by positivity : (0 : ℝ) ≤ (x : ℝ))
    have hmid : (N : ℝ) * ((1 / (p : ℝ)) * (x : ℝ) *
        (N : ℝ) ^ ((Real.log (p : ℝ) / Real.log 2 - 3) / 3)) =
        (1 / (p : ℝ)) * (N : ℝ) ^ (Real.log (p : ℝ) / Real.log 2 / 3) * (x : ℝ) := by
      rw [← hpow_eq]; ring
    linarith [show (0 : ℝ) < (syrTupleCP p c x k : ℝ) by exact_mod_cast hCpos]
  have htail := finite_N_prefix_stopping_upper_tail p c k L N hp_odd hc_odd hk1 (by omega) hpow
  have h34 : ((3 : ℝ) / 4) ^ (L - 1) = (4 : ℝ) / 3 * ((3 : ℝ) / 4) ^ L := by
    calc _ = (4 : ℝ) / 3 * (((3 : ℝ) / 4) ^ (L - 1) * (3 / 4)) := by ring
      _ = (4 : ℝ) / 3 * ((3 : ℝ) / 4) ^ ((L - 1) + 1) := by rw [pow_succ]
      _ = _ := by rw [show (L - 1) + 1 = L by omega]
  have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ ((L : ℝ) / 3) := by
    rw [← Real.rpow_natCast (2 : ℝ)]
    have : 3 * (k : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 3 * k ≤ L by omega)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hprod : ((3 : ℝ) / 4) ^ L * (2 : ℝ) ^ ((L : ℝ) / 3) ≤ (2 : ℝ) ^ (-((L : ℝ) / 13)) := by
    have hr := Real.rpow_le_rpow (by positivity)
      (by norm_num : ((27 : ℝ) / 32) ^ 13 ≤ (2 : ℝ) ^ (-(3 : ℝ)))
      (by positivity : (0 : ℝ) ≤ (L : ℝ) / 39)
    rw [← Real.rpow_natCast _ 13, ← Real.rpow_mul (by positivity),
      show ((27 : ℝ) / 32) = ((3 : ℝ) / 4) ^ 3 * 2 by norm_num,
      Real.mul_rpow (by positivity) (by norm_num),
      ← Real.rpow_natCast ((3 : ℝ) / 4) 3, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num)] at hr
    push_cast at hr
    rw [show (3 : ℝ) * (13 * ((L : ℝ) / 39)) = (L : ℝ) by ring,
      show (13 : ℝ) * ((L : ℝ) / 39) = (L : ℝ) / 3 by ring,
      show (-(3 : ℝ)) * ((L : ℝ) / 39) = -((L : ℝ) / 13) by ring, Real.rpow_natCast] at hr
    exact hr
  have hcoef : (2 : ℝ) / 3 * (2 : ℝ) ^ ((1 : ℝ) / 13) ≤ 1 := by
    have h := Real.rpow_le_rpow (by norm_num) (by norm_num : (2 : ℝ) ≤ ((3 : ℝ) / 2) ^ 13)
      (by norm_num : (0 : ℝ) ≤ 1 / 13)
    rw [← Real.rpow_natCast _ 13, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h; linarith
  have hratio : (∑ j ∈ Finset.range k, (Nat.choose (L - 1) j : ℝ)) / (2 : ℝ) ^ (L - 1) ≤
      (N : ℝ) ^ (-(1 : ℝ) / 13) := by
    have hb := div_le_div_of_nonneg_right
      (binomial_lower_chernoff (L - 1) k (s := (1 : ℝ) / 2) (by norm_num) (by norm_num))
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (L - 1))
    have heq : (1 + (1 : ℝ) / 2) ^ (L - 1) * ((1 : ℝ) / 2) / ((1 : ℝ) / 2) ^ k / (2 : ℝ) ^ (L - 1) =
        (2 : ℝ) / 3 * (((3 : ℝ) / 4) ^ L * (2 : ℝ) ^ k) := by
      have h1 : ((3 : ℝ) / 4) ^ (L - 1) = (1 + (1 : ℝ) / 2) ^ (L - 1) / (2 : ℝ) ^ (L - 1) := by
        rw [← div_pow]; norm_num
      have h2 : (2 : ℝ) ^ k = (((1 : ℝ) / 2) ^ k)⁻¹ := by rw [← inv_pow]; norm_num
      have h3 : (1 + (1 : ℝ) / 2) ^ (L - 1) / (2 : ℝ) ^ (L - 1) = (4 : ℝ) / 3 * ((3 : ℝ) / 4) ^ L :=
        h1.symm.trans h34
      calc (1 + (1 : ℝ) / 2) ^ (L - 1) * ((1 : ℝ) / 2) / ((1 : ℝ) / 2) ^ k / (2 : ℝ) ^ (L - 1)
          = ((1 + (1 : ℝ) / 2) ^ (L - 1) / (2 : ℝ) ^ (L - 1)) * (1 / 2) * (((1 : ℝ) / 2) ^ k)⁻¹ := by ring
        _ = (4 : ℝ) / 3 * ((3 : ℝ) / 4) ^ L * (1 / 2) * (2 : ℝ) ^ k := by rw [h3, h2]
        _ = (2 : ℝ) / 3 * (((3 : ℝ) / 4) ^ L * (2 : ℝ) ^ k) := by ring
    rw [heq] at hb
    have hlog2 := log2_nat_ub (by omega : 1 ≤ N)
    have hN_ub : (2 : ℝ) / 3 * (2 : ℝ) ^ (-((L : ℝ) / 13)) ≤ (N : ℝ) ^ (-(1 : ℝ) / 13) := by
      rw [← exp2_log2_val (by omega : 1 ≤ N), ← Real.rpow_mul (by norm_num)]
      have h1 : (2 : ℝ) ^ (-((L : ℝ) / 13)) ≤
          (2 : ℝ) ^ ((1 : ℝ) / 13) * (2 : ℝ) ^ (Real.log (N : ℝ) / Real.log 2 * (-(1 : ℝ) / 13)) := by
        rw [← Real.rpow_add (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (Real.log (N : ℝ) / Real.log 2 * (-(1 : ℝ) / 13)) by positivity]
    exact le_trans hb (le_trans (by gcongr; exact le_trans (by gcongr) hprod) hN_ub)
  calc _ ≤ (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 13) := by
          refine le_trans (by exact_mod_cast Finset.card_le_card hsub) (le_trans htail ?_)
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
    _ = (N : ℝ) ^ ((12 : ℝ) / 13) := by
          rw [show -(1 : ℝ) / 13 = -(1 / 13 : ℝ) by ring, nat_mul_rpow_neg_eq (by omega)]; norm_num

end PostTaoBridge.OddCUniversalPAndLogDensityBase

/- APAF Bioinformatics | OddCUniversalPAndLogDensityBase.lean | Approved | 2026-12-28 -/
