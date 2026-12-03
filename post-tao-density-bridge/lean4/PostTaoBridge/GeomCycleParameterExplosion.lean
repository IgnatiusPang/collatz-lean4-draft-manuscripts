/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoLogMeasureSharp
import PostTaoBridge.DyadicShellNaturalDensity

/-!
# Geometric Cycle Parameter Explosion & Padé `κ = 14` Exclusion (`B01`)

Connects the unconditional Padé two-logarithm measure (`TwoLogMeasureSharp.linear_form_kappa14_tight_small`,
`κ = 14`, `K₁₄ = 15 * 10^55`) to Collatz cycle minima and the dyadic-shell framework of
`PostTaoBridge.DyadicShellNaturalDensity`:

1. **`cycleDen_pade_kappa14_lower_bound`:**
   For every `(S, A)` with `1 ≤ S` and `3^A < 2^S`,
   `2^S / (30 * 10^55 * S^14) ≤ (2^S - 3^A : ℝ)`.
2. **`collatz_cycle_unconditional_kappa14_min_cap`:**
   For any Collatz cycle `(x : Fin A → ℕ)` (`1 ≤ A`, `1 ≤ S`, `∀ j, n ≤ x j`, `1 ≤ n`,
   `∏ j, (3 * x j + 1) = 2^S * ∏ j, x j`), `3^A < 2^S` and unconditionally
   `(n : ℝ) ≤ (5 * 10^55 : ℝ) * (S : ℝ)^15`.
3. **`cycle_min_dyadic_shell_parameter_explosion`:**
   Every non-trivial Collatz cycle whose minimum sits in dyadic shell `[2^k, 2^(k+1))`
   forces `(2 : ℝ)^k ≤ (5 * 10^55 : ℝ) * (S : ℝ)^15`.
4. **`bounded_period_cycle_minima_natural_density_zero` & `polylog_period_collatz_cycle_shell_exclusion`:**
   Bounded-period cycle minima have `HasDyadicShellDecay` and `HasNaturalDensityZero`; moreover,
   any Collatz cycle family whose length satisfies a polylogarithmic bound `S ≤ C * (k + 1)^m`
   (`k = ⌊log₂ n⌋`) is completely excluded across all dyadic shells `k ≥ k₀`.
-/

namespace PostTaoBridge.GeomCycleParameterExplosion

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open PostTaoBridge.DyadicShellNaturalDensity

/-- A positive integer `n` is the minimum element of an `(A, S)` Collatz cycle (`1 ≤ A`, `1 ≤ S`). -/
def HasCollatzCycleWith (n A S : ℕ) : Prop :=
  1 ≤ n ∧ 1 ≤ A ∧ 1 ≤ S ∧
  ∃ x : Fin A → ℕ, (∀ j : Fin A, n ≤ x j) ∧
    (∏ j : Fin A, (3 * x j + 1)) = 2 ^ S * ∏ j : Fin A, x j

private lemma three_pow_lt_two_pow_exp_le {A S : ℕ} (hlt : 3 ^ A < 2 ^ S) : A ≤ S := by
  by_contra hnot
  have hgt : S < A := Nat.lt_of_not_le hnot
  have h2le3 : 2 ^ A ≤ 3 ^ A := Nat.pow_le_pow_left (by decide) A
  have hSltA : 2 ^ S < 2 ^ A := Nat.pow_lt_pow_right (by decide) hgt
  omega

/-- **Unconditional Padé `κ = 14` Denominator Lower Bound:**
for all `1 ≤ S` and `3^A < 2^S`, `2^S / (30 * 10^55 * S^14) ≤ (2^S - 3^A : ℝ)`. -/
theorem cycleDen_pade_kappa14_lower_bound (S A : ℕ) (hS : 1 ≤ S) (hlt : 3 ^ A < 2 ^ S) :
    (2 : ℝ) ^ S / ((30 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) ≤ ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by
  have hsub : ((2 ^ S - 3 ^ A : ℕ) : ℝ) = (2 : ℝ) ^ S - (3 : ℝ) ^ A := by
    rw [Nat.cast_sub hlt.le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  rw [hsub]
  have hS_real : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hS14 : (1 : ℝ) ≤ (S : ℝ) ^ 14 := one_le_pow₀ hS_real
  have hden_ge : (2 : ℝ) ≤ (30 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14 := by nlinarith
  by_cases hhalf : 2 * 3 ^ A ≤ 2 ^ S
  · have hhalfR : 2 * (3 : ℝ) ^ A ≤ (2 : ℝ) ^ S := by exact_mod_cast hhalf
    have hdiff : (2 : ℝ) ^ S / 2 ≤ (2 : ℝ) ^ S - (3 : ℝ) ^ A := by linarith
    have hinv : (2 : ℝ) ^ S / ((30 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) ≤ (2 : ℝ) ^ S / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
    exact hinv.trans hdiff
  · push Not at hhalf
    have hhalfR : (2 : ℝ) ^ S < 2 * (3 : ℝ) ^ A := by exact_mod_cast hhalf
    have hAS : A ≤ S := three_pow_lt_two_pow_exp_le hlt
    have hlin := linear_form_kappa14_tight_small S A hS hAS
    have hpos := linear_form_pos A S hlt
    rw [abs_of_pos hpos] at hlin
    have hform : (1 : ℝ) / ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) ≤
        (S : ℝ) * log 2 - (A : ℝ) * log 3 := by
      rw [div_le_iff₀ (by positivity)]
      exact hlin
    have hpow_sub := pow_sub_ge_linear_form A S
    have h3pos : (0 : ℝ) ≤ (3 : ℝ) ^ A := by positivity
    have hmul : (2 : ℝ) ^ S / ((30 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) ≤
        (3 : ℝ) ^ A * ((S : ℝ) * log 2 - (A : ℝ) * log 3) := by
      calc
        (2 : ℝ) ^ S / ((30 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14)
            = ((2 : ℝ) ^ S / 2) * ((1 : ℝ) / ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14)) := by ring
        _ ≤ (3 : ℝ) ^ A * ((1 : ℝ) / ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (3 : ℝ) ^ A * ((S : ℝ) * log 2 - (A : ℝ) * log 3) :=
          mul_le_mul_of_nonneg_left hform h3pos
    exact hmul.trans hpow_sub

private lemma prod_ge_min_pow {A : ℕ} (x : Fin A → ℕ) (n : ℕ) (hn : 1 ≤ n)
    (hx : ∀ j : Fin A, n ≤ x j) : 1 ≤ ∏ j : Fin A, x j :=
  Finset.prod_pos fun j _ => lt_of_lt_of_le hn (hx j)

private lemma prod_lt_prod_nat {A : ℕ} (f g : Fin A → ℕ) (hA : 1 ≤ A)
    (hf : ∀ j : Fin A, 0 < f j) (hfg : ∀ j : Fin A, f j < g j) :
    (∏ j : Fin A, f j) < ∏ j : Fin A, g j := by
  have hne : (Finset.univ : Finset (Fin A)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hA)
  have hgen : ∀ s : Finset (Fin A), s.Nonempty → (∀ j ∈ s, 0 < f j) → (∀ j ∈ s, f j < g j) →
      (∏ j ∈ s, f j) < ∏ j ∈ s, g j := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp at hs
    | @insert a s ha ih =>
      intro hf_s hfg_s
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      by_cases hse : s.Nonempty
      · have ih' := ih hse (fun j hj => hf_s j (Finset.mem_insert_of_mem hj))
          (fun j hj => hfg_s j (Finset.mem_insert_of_mem hj))
        exact Nat.mul_lt_mul'' (hfg_s a (Finset.mem_insert_self a s)) ih'
      · rw [Finset.not_nonempty_iff_eq_empty] at hse
        subst hse
        simpa using hfg_s a (Finset.mem_insert_self a ∅)
  exact hgen Finset.univ hne (fun j _ => hf j) (fun j _ => hfg j)

/-- **Unconditional Padé `κ = 14` Minimum-Element Polynomial Cap:**
every `(A, S)` Collatz cycle with odd elements `≥ n ≥ 1` satisfies
`3^A < 2^S` and `(n : ℝ) ≤ (5 * 10^55 : ℝ) * (S : ℝ)^15`. -/
theorem collatz_cycle_unconditional_kappa14_min_cap (n A S : ℕ)
    (hcyc : HasCollatzCycleWith n A S) :
    3 ^ A < 2 ^ S ∧ (n : ℝ) ≤ (5 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 15 := by
  rcases hcyc with ⟨hn, hA, hS, x, hx, hprod⟩
  have hpx_pos : 0 < ∏ j : Fin A, x j := prod_ge_min_pow x n hn hx
  have hpx_le : (∏ j : Fin A, (3 * x j)) < ∏ j : Fin A, (3 * x j + 1) :=
    prod_lt_prod_nat (fun j => 3 * x j) (fun j => 3 * x j + 1) hA
      (fun j => by have := hx j; omega) (fun j => by omega)
  have h3_prod : (∏ j : Fin A, (3 * x j)) = 3 ^ A * ∏ j : Fin A, x j := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hlt_mul : 3 ^ A * ∏ j : Fin A, x j < 2 ^ S * ∏ j : Fin A, x j := by
    rw [← h3_prod, ← hprod]
    exact hpx_le
  have hlt : 3 ^ A < 2 ^ S := Nat.lt_of_mul_lt_mul_right hlt_mul
  have hstep : ∀ j : Fin A, (3 * x j + 1) * n ≤ (3 * n + 1) * x j := fun j => by
    have := hx j; nlinarith
  have hprod_le : (∏ j : Fin A, ((3 * x j + 1) * n)) ≤ ∏ j : Fin A, ((3 * n + 1) * x j) := by
    have hgen : ∀ s : Finset (Fin A), (∏ j ∈ s, ((3 * x j + 1) * n)) ≤
        ∏ j ∈ s, ((3 * n + 1) * x j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact Nat.mul_le_mul (hstep a) ih
    exact hgen Finset.univ
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, hprod] at hprod_le
  have h2n_mul : (2 ^ S * n ^ A) * (∏ j : Fin A, x j) ≤ (3 * n + 1) ^ A * (∏ j : Fin A, x j) := by
    calc
      (2 ^ S * n ^ A) * (∏ j : Fin A, x j) = (2 ^ S * ∏ j : Fin A, x j) * n ^ A := by ring
      _ ≤ (3 * n + 1) ^ A * (∏ j : Fin A, x j) := hprod_le
  have h2n_le : 2 ^ S * n ^ A ≤ (3 * n + 1) ^ A :=
    Nat.le_of_mul_le_mul_right h2n_mul hpx_pos
  have h2nR : (2 : ℝ) ^ S * (n : ℝ) ^ A ≤ (3 * (n : ℝ) + 1) ^ A := by exact_mod_cast h2n_le
  have hlog : Real.log ((2 : ℝ) ^ S * (n : ℝ) ^ A) ≤ Real.log ((3 * (n : ℝ) + 1) ^ A) :=
    Real.log_le_log (by positivity) h2nR
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlin_ub : (S : ℝ) * log 2 - (A : ℝ) * log 3 ≤ (A : ℝ) * Real.log (1 + 1 / (3 * (n : ℝ))) := by
    have hsplit_lhs : Real.log ((2 : ℝ) ^ S * (n : ℝ) ^ A) =
        (S : ℝ) * log 2 + (A : ℝ) * log (n : ℝ) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h3n1 : 3 * (n : ℝ) + 1 = (3 * (n : ℝ)) * (1 + 1 / (3 * (n : ℝ))) := by field_simp
    have hsplit_rhs : Real.log ((3 * (n : ℝ) + 1) ^ A) =
        (A : ℝ) * log 3 + (A : ℝ) * log (n : ℝ) + (A : ℝ) * log (1 + 1 / (3 * (n : ℝ))) := by
      rw [Real.log_pow, h3n1, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      ring
    rw [hsplit_lhs, hsplit_rhs] at hlog
    linarith
  have hlog1u : Real.log (1 + 1 / (3 * (n : ℝ))) ≤ 1 / (3 * (n : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (3 * (n : ℝ)))
    linarith
  have hlin_ub2 : (S : ℝ) * log 2 - (A : ℝ) * log 3 ≤ (A : ℝ) / (3 * (n : ℝ)) := by
    calc
      (S : ℝ) * log 2 - (A : ℝ) * log 3 ≤ (A : ℝ) * Real.log (1 + 1 / (3 * (n : ℝ))) := hlin_ub
      _ ≤ (A : ℝ) * (1 / (3 * (n : ℝ))) := mul_le_mul_of_nonneg_left hlog1u (by positivity)
      _ = (A : ℝ) / (3 * (n : ℝ)) := by ring
  have hAS : A ≤ S := three_pow_lt_two_pow_exp_le hlt
  have hk14 := linear_form_kappa14_tight_small S A hS hAS
  have hpos := linear_form_pos A S hlt
  rw [abs_of_pos hpos] at hk14
  have hle_prod : (1 : ℝ) ≤ ((A : ℝ) / (3 * (n : ℝ))) * ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) :=
    hk14.trans (mul_le_mul_of_nonneg_right hlin_ub2 (by positivity))
  have hAS_R : (A : ℝ) ≤ (S : ℝ) := by exact_mod_cast hAS
  have hle_S : (1 : ℝ) ≤ ((S : ℝ) / (3 * (n : ℝ))) * ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) := by
    refine hle_prod.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact div_le_div_of_nonneg_right hAS_R (by positivity)
  have hfinal : (n : ℝ) ≤ (5 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 15 := by
    have hmul3 : 3 * (n : ℝ) ≤ (S : ℝ) * ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) := by
      have h1 : (1 : ℝ) * (3 * (n : ℝ)) ≤
          (((S : ℝ) / (3 * (n : ℝ))) * ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14)) * (3 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hle_S (by positivity)
      have h2 : (((S : ℝ) / (3 * (n : ℝ))) * ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14)) * (3 * (n : ℝ)) =
          (S : ℝ) * ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) := by field_simp
      linarith
    have hpow15 : (S : ℝ) * ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) = 3 * ((5 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 15) := by
      rw [pow_succ]; ring
    linarith
  exact ⟨hlt, hfinal⟩

/-- **Dyadic-Shell Parameter Explosion:**
if `n` lies in dyadic shell `[2^k, 2^(k+1))` and `HasCollatzCycleWith n A S`, then
`(2 : ℝ)^k ≤ (5 * 10^55 : ℝ) * (S : ℝ)^15`. -/
theorem cycle_min_dyadic_shell_parameter_explosion (n k A S : ℕ)
    (hk : 2 ^ k ≤ n) (hcyc : HasCollatzCycleWith n A S) :
    (2 : ℝ) ^ k ≤ (5 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 15 := by
  have hkR : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hk
  exact hkR.trans (collatz_cycle_unconditional_kappa14_min_cap n A S hcyc).2

/-- **Bounded-Period Cycle Minima Have Natural Density Zero:**
for every fixed period cap `S₀`, the set of cycle minima with `S ≤ S₀` has `HasDyadicShellDecay`
and therefore `HasNaturalDensityZero`. -/
theorem bounded_period_cycle_minima_natural_density_zero (S₀ : ℕ) :
    let E_S := {n : ℕ | ∃ A S, S ≤ S₀ ∧ HasCollatzCycleWith n A S}
    HasDyadicShellDecay E_S ∧ HasNaturalDensityZero E_S := by
  intro E_S
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((5 * 10 ^ 55 : ℝ) * (S₀ : ℝ) ^ 15)
  have h2pow : ∀ k, k ≤ 2 ^ k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hp : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ, Nat.mul_two]; omega
  have hempty : ∀ k, k₀ ≤ k → dyadicShell E_S k = ∅ := by
    intro k hk
    rw [Finset.eq_empty_iff_forall_notMem]
    intro n hn
    rw [dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
    rcases hn.2 with ⟨A, S, hSS₀, hcyc⟩
    have hexp := cycle_min_dyadic_shell_parameter_explosion n k A S hn.1.1 hcyc
    have hSR : (S : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hSS₀
    have hS15 : (S : ℝ) ^ 15 ≤ (S₀ : ℝ) ^ 15 := pow_le_pow_left₀ (by positivity) hSR 15
    have h2k_le : (2 : ℝ) ^ k ≤ (5 * 10 ^ 55 : ℝ) * (S₀ : ℝ) ^ 15 :=
      hexp.trans (mul_le_mul_of_nonneg_left hS15 (by positivity))
    have hk_le_2k : (k₀ : ℝ) ≤ (2 : ℝ) ^ k := by
      have : k₀ ≤ 2 ^ k := le_trans hk (h2pow k)
      exact_mod_cast this
    linarith
  have hdecay : HasDyadicShellDecay E_S := by
    rw [HasDyadicShellDecay, Metric.tendsto_atTop]
    intro ε hε
    refine ⟨k₀, fun k hk => ?_⟩
    unfold dyadicShellDensity
    rw [hempty k hk, Finset.card_empty, Nat.cast_zero, zero_div, Real.dist_eq, sub_zero, abs_zero]
    exact hε
  exact ⟨hdecay, dyadic_shell_decay_implies_natural_density_zero E_S hdecay⟩

/-- **Polylogarithmic-Period Dyadic-Shell Cycle Exclusion (`k → ∞`):**
for any polynomial-in-`log₂ n` cycle period bound `(S : ℝ) ≤ C * (k + 1 : ℝ)^m` (`k = ⌊log₂ n⌋`),
there exists an explicit shell threshold `k₀` beyond which no such Collatz cycle can exist. -/
theorem polylog_period_collatz_cycle_shell_exclusion (C : ℝ) (hC : 0 ≤ C) (m : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ n A S : ℕ, 2 ^ k ≤ n →
      (S : ℝ) ≤ C * ((k + 1 : ℕ) : ℝ) ^ m → ¬ HasCollatzCycleWith n A S := by
  let D : ℝ := (5 * 10 ^ 55 : ℝ) * C ^ 15
  let E := 15 * m
  have htend : Filter.Tendsto (fun k : ℕ => D * ((k + 1 : ℕ) : ℝ) ^ E / (2 : ℝ) ^ k)
      Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun k : ℕ => ((k : ℝ) ^ E) * (1 / 2 : ℝ) ^ k)
        Filter.atTop (nhds 0) :=
      tendsto_pow_const_mul_const_pow_of_abs_lt_one E (by norm_num : |(1 / 2 : ℝ)| < 1)
    have hshift : Filter.Tendsto (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ E) * (1 / 2 : ℝ) ^ (k + 1))
        Filter.atTop (nhds 0) := hlin.comp (Filter.tendsto_add_atTop_nat 1)
    have hconst := hshift.const_mul (2 * D)
    have hsimp : (fun k : ℕ => (2 * D) * ((((k + 1 : ℕ) : ℝ) ^ E) * (1 / 2 : ℝ) ^ (k + 1))) =
        (fun k : ℕ => D * ((k + 1 : ℕ) : ℝ) ^ E / (2 : ℝ) ^ k) := by
      funext k
      rw [pow_succ, one_div, inv_pow, ← div_eq_mul_inv]
      ring
    rw [mul_zero] at hconst
    exact hsimp ▸ hconst
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨k₀, hk₀⟩ := htend 1 (by norm_num)
  refine ⟨k₀, fun k hk n A S h2k hSbd hcyc => ?_⟩
  have hexp := cycle_min_dyadic_shell_parameter_explosion n k A S h2k hcyc
  have hS_pow : (S : ℝ) ^ 15 ≤ (C * ((k + 1 : ℕ) : ℝ) ^ m) ^ 15 :=
    pow_le_pow_left₀ (Nat.cast_nonneg S) hSbd 15
  have hrhs : (5 * 10 ^ 55 : ℝ) * (C * ((k + 1 : ℕ) : ℝ) ^ m) ^ 15 =
      D * ((k + 1 : ℕ) : ℝ) ^ E := by
    dsimp [D, E]
    rw [mul_pow, ← pow_mul, mul_comm m 15]
    ring
  have h2k_le : (2 : ℝ) ^ k ≤ D * ((k + 1 : ℕ) : ℝ) ^ E :=
    hexp.trans ((mul_le_mul_of_nonneg_left hS_pow (by positivity)).trans_eq hrhs)
  have hratio_ge : 1 ≤ D * ((k + 1 : ℕ) : ℝ) ^ E / (2 : ℝ) ^ k :=
    (one_le_div (by positivity)).mpr h2k_le
  have hD_nn : 0 ≤ D := mul_nonneg (by positivity) (pow_nonneg hC 15)
  have hdist := hk₀ k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (mul_nonneg hD_nn (by positivity)) (by positivity))] at hdist
  linarith

end PostTaoBridge.GeomCycleParameterExplosion
