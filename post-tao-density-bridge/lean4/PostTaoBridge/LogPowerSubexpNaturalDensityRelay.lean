/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.SingleExpRelayHierarchy

/-!
# Campaign 10 Part 2B: Diagonalisation to Unconditional `exp((log n)^(63/64))` Density `1`

Diagonalises `multileg_single_exponential_dyadic_shell_hierarchy` (`SingleExpRelayHierarchy.lean`)
with `r(K) = Nat.log 2 K / 6 - 4` (`2^128 ≤ K`) to prove `unconditional_collatz_log_power_subexp_nat_density_one`:
stretched-exponential shell decay `2^(-2^(Nat.log 2 K / 6 + 4))` and strict Natural Density `1`
at threshold `n ^ ((log n) ^ (-1/64)) = exp((log n) ^ (63/64))`.
-/

namespace PostTaoBridge.LogPowerSubexpNaturalDensityRelay

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.SubpolynomialNaturalDensityRelay

/-! ## 3. Diagonalisation: Stretched-Exponential Decay & `exp((log n)^(63/64))` Density `1` -/

private lemma rpow_neg_one_sixtyfourth_lower (v : ℕ) (hv : 128 ≤ v) (x : ℝ)
    (hx1 : 1 ≤ x) (hx_le : x ≤ (2 : ℝ) ^ (v + 1)) :
    (9 / 10 : ℝ) ^ (v / 6 - 3) ≤ x ^ (-(1 / 64 : ℝ)) := by
  have h910_8 : (9 / 10 : ℝ) ^ 8 ≤ (1 / 2 : ℝ) := by norm_num
  have hvr : v + 1 ≤ 8 * (v / 6 - 3) := by omega
  have hpow910 : (9 / 10 : ℝ) ^ (v / 6 - 3) ≤ (1 / 2 : ℝ) ^ (((v + 1 : ℕ) : ℝ) / 64) := by
    have h1 : (9 / 10 : ℝ) ^ (v / 6 - 3) ≤ ((1 / 2 : ℝ) ^ (1 / 8 : ℝ)) ^ (v / 6 - 3) := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have h9 := Real.rpow_le_rpow (by positivity) h910_8 (by norm_num : (0 : ℝ) ≤ 1 / 8)
      have h9eq : (((9 / 10 : ℝ) ^ 8) ^ (1 / 8 : ℝ)) = 9 / 10 := by
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num)]; norm_num
      rwa [h9eq] at h9
    have h2 : ((1 / 2 : ℝ) ^ (1 / 8 : ℝ)) ^ (v / 6 - 3) =
        (1 / 2 : ℝ) ^ (((v / 6 - 3 : ℕ) : ℝ) / 8) := by
      rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / 8 : ℝ)), ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have h3 : (1 / 2 : ℝ) ^ (((v / 6 - 3 : ℕ) : ℝ) / 8) ≤
        (1 / 2 : ℝ) ^ (((v + 1 : ℕ) : ℝ) / 64) := by
      refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
      have hvrR : ((v + 1 : ℕ) : ℝ) ≤ 8 * ((v / 6 - 3 : ℕ) : ℝ) := by exact_mod_cast hvr
      linarith
    exact h1.trans (h2.trans_le h3)
  have hx_rpow : ((2 : ℝ) ^ (v + 1)) ^ (-(1 / 64 : ℝ)) ≤ x ^ (-(1 / 64 : ℝ)) := by
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (v + 1)),
      Real.rpow_neg (by linarith : 0 ≤ x)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith : 0 < x) _)
      (Real.rpow_le_rpow (by linarith : 0 ≤ x) hx_le (by norm_num))
  have hpow_simple : (1 / 2 : ℝ) ^ (((v + 1 : ℕ) : ℝ) / 64) = ((2 : ℝ) ^ (v + 1)) ^ (-(1 / 64 : ℝ)) := by
    have h12 : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
    rw [h12, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  exact hpow910.trans (hpow_simple ▸ hx_rpow)

private lemma linear_r_le_two_pow_diag (v : ℕ) (hv : 128 ≤ v) :
    18 + 10 * (v / 6 - 4) ≤ 2 ^ (v / 6 + 4) := by
  have hw : 21 ≤ v / 6 := by omega
  have hlin : ∀ w : ℕ, 21 ≤ w → 10 * w ≤ 2 ^ (w + 4) := by
    intro w hw'
    induction w, hw' using Nat.le_induction with
    | base => decide
    | succ w hw' ih =>
        rw [show w + 1 + 4 = (w + 4) + 1 by omega, pow_succ', Nat.two_mul]
        omega
  have h1 : 10 * (v / 6) ≤ 2 ^ (v / 6 + 4) := hlin (v / 6) hw
  omega

private lemma log_power_subexp_shell_decay_bound (K : ℕ) (hK : 2 ^ 128 ≤ K) :
    let f : ℕ → ℝ := fun n => (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (-(1 / 64 : ℝ)))
    dyadicShellDensity (collatzExceptionalSet f) K ≤
      (2 : ℝ) ^ (-((2 ^ (Nat.log 2 K / 6 + 4) : ℕ) : ℝ)) := by
  intro f
  let v := Nat.log 2 K
  let r := v / 6 - 4
  have hv_ge : 128 ≤ v := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hK
  have hr1_eq : r + 1 = v / 6 - 3 := by dsimp [r]; omega
  have hK_ge16 : 16 ≤ K := le_trans (by decide) (le_trans (Nat.pow_le_pow_right (by decide) (by omega : 16 ≤ 128)) hK)
  have hsub : dyadicShell (collatzExceptionalSet f) K ⊆
      dyadicShell (collatzExceptionalSet (fun n => (n : ℝ) ^ ((9 / 10 : ℝ) ^ (r + 1)))) K := by
    intro n hn
    rw [dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn ⊢
    rcases hn with ⟨⟨hn_lo, hn_hi⟩, hn1, hn_exc⟩
    refine ⟨⟨hn_lo, hn_hi⟩, hn1, ?_⟩
    have hn_ge2_16 : (2 ^ 16 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (Nat.pow_le_pow_right (by decide) hK_ge16) hn_lo
    have hlogn_ge : 1 ≤ Real.log (n : ℝ) := by
      have h1 : Real.log (2 ^ 16 : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hn_ge2_16
      rw [Real.log_pow] at h1
      have h16 : (1 : ℝ) ≤ (16 : ℝ) * Real.log 2 := by linarith [real_log_two_ge_half]
      exact h16.trans (by simpa using h1)
    have hlogn_le : Real.log (n : ℝ) ≤ (2 : ℝ) ^ (v + 1) := by
      have hn_ltR : (n : ℝ) < (2 : ℝ) ^ (K + 1) := by exact_mod_cast hn_hi
      have hln : Real.log (n : ℝ) < ((K + 1 : ℕ) : ℝ) * Real.log 2 := by
        have := Real.log_lt_log (by exact_mod_cast (by omega : 0 < n)) hn_ltR
        rwa [Real.log_pow] at this
      have hK_R : (16 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge16
      have hK_prod : ((K + 1 : ℕ) : ℝ) * Real.log 2 ≤ (K : ℝ) := by
        calc ((K + 1 : ℕ) : ℝ) * Real.log 2
            ≤ ((K : ℝ) + 1) * (4 / 5 : ℝ) := by
              push_cast; exact mul_le_mul_of_nonneg_left real_log_two_le_four_fifths (by linarith)
          _ ≤ (K : ℝ) := by linarith
      have hK_lt : (K : ℝ) < (2 : ℝ) ^ (v + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) K
      linarith
    have hθ_le := rpow_neg_one_sixtyfourth_lower v hv_ge (Real.log (n : ℝ)) hlogn_ge hlogn_le
    rw [← hr1_eq] at hθ_le
    have hf_ge : (n : ℝ) ^ ((9 / 10 : ℝ) ^ (r + 1)) ≤ f n :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hθ_le
    exact lt_of_le_of_lt hf_ge hn_exc
  have hdens_le : dyadicShellDensity (collatzExceptionalSet f) K ≤
      dyadicShellDensity (collatzExceptionalSet (fun n => (n : ℝ) ^ ((9 / 10 : ℝ) ^ (r + 1)))) K := by
    unfold dyadicShellDensity
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
  have hhier := multileg_single_exponential_dyadic_shell_hierarchy r K
  have hv_le_K : 2 ^ v ≤ K := Nat.pow_log_le_self 2 (by omega)
  have hexp_mul : 2 ^ (v / 6 + 5) * 2 ^ (5 * r + 15) ≤ K := by
    have h1 : (v / 6 + 5) + (5 * r + 15) ≤ v := by dsimp [r]; omega
    calc 2 ^ (v / 6 + 5) * 2 ^ (5 * r + 15) = 2 ^ ((v / 6 + 5) + (5 * r + 15)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) h1
      _ ≤ K := hv_le_K
  have hdiv_ge : ((2 ^ (v / 6 + 5) : ℕ) : ℝ) ≤ (K : ℝ) / ((2 ^ (5 * r + 15) : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by positivity)]; exact_mod_cast hexp_mul
  have hlin_diag : 18 + 10 * r ≤ 2 ^ (v / 6 + 4) := linear_r_le_two_pow_diag v hv_ge
  have hexp_comb : ((18 + 10 * r : ℕ) : ℝ) - (K : ℝ) / ((2 ^ (5 * r + 15) : ℕ) : ℝ) ≤
      -((2 ^ (v / 6 + 4) : ℕ) : ℝ) := by
    have h2_54_R : ((2 ^ (v / 6 + 5) : ℕ) : ℝ) = 2 * ((2 ^ (v / 6 + 4) : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ^ (v / 6 + 5) = 2 * 2 ^ (v / 6 + 4) by
        rw [show v / 6 + 5 = (v / 6 + 4) + 1 by omega, pow_succ'])
    have hlin_R : ((18 + 10 * r : ℕ) : ℝ) ≤ ((2 ^ (v / 6 + 4) : ℕ) : ℝ) := by
      exact_mod_cast hlin_diag
    linarith
  have hcombine : (2 ^ (18 + 10 * r) : ℝ) * (2 : ℝ) ^ (-(K : ℝ) / ((2 ^ (5 * r + 15) : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (-((2 ^ (v / 6 + 4) : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast (2 : ℝ) (18 + 10 * r), ← Real.rpow_add (by norm_num),
      neg_div, ← sub_eq_add_neg]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_comb
  exact hdens_le.trans (hhier.trans hcombine)

/-- **Principal Declaration 5 (`unconditional_collatz_log_power_subexp_nat_density_one`):**
Diagonalises `multileg_single_exponential_dyadic_shell_hierarchy` with `r(K) = Nat.log 2 K / 6 - 4`
to break the `log log n` ceiling and prove unconditional strict Natural Density `1`
(`HasDyadicShellDecay`, `HasNaturalDensityZero`, `HasNatDensityOne`) at the sub-exponential threshold
`n ^ ((Real.log n) ^ (-1 / 64)) = Real.exp ((Real.log n) ^ (63 / 64))`. -/
theorem unconditional_collatz_log_power_subexp_nat_density_one :
    let f : ℕ → ℝ := fun n => (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (-(1 / 64 : ℝ)))
    (∀ n : ℕ, 2 ≤ n → f n = Real.exp ((Real.log (n : ℝ)) ^ (63 / 64 : ℝ))) ∧
    (∀ K : ℕ, 2 ^ 128 ≤ K →
      dyadicShellDensity (collatzExceptionalSet f) K ≤
        (2 : ℝ) ^ (-((2 ^ (Nat.log 2 K / 6 + 4) : ℕ) : ℝ))) ∧
    HasDyadicShellDecay (collatzExceptionalSet f) ∧
    HasNaturalDensityZero (collatzExceptionalSet f) ∧
    HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMin n : ℝ))) := by
  intro f
  have hlog_id : ∀ n : ℕ, 2 ≤ n → f n = Real.exp ((Real.log (n : ℝ)) ^ (63 / 64 : ℝ)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    dsimp [f]
    rw [Real.rpow_def_of_pos hn_pos]
    congr 1
    calc Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (-(1 / 64 : ℝ))
        = (Real.log (n : ℝ)) ^ (1 : ℝ) * (Real.log (n : ℝ)) ^ (-(1 / 64 : ℝ)) := by
          rw [Real.rpow_one]
      _ = (Real.log (n : ℝ)) ^ ((1 : ℝ) + -(1 / 64 : ℝ)) := (Real.rpow_add hlog_pos _ _).symm
      _ = (Real.log (n : ℝ)) ^ (63 / 64 : ℝ) := by norm_num
  have hshell : ∀ K : ℕ, 2 ^ 128 ≤ K →
      dyadicShellDensity (collatzExceptionalSet f) K ≤
        (2 : ℝ) ^ (-((2 ^ (Nat.log 2 K / 6 + 4) : ℕ) : ℝ)) :=
    log_power_subexp_shell_decay_bound
  have hdecay : HasDyadicShellDecay (collatzExceptionalSet f) := by
    rw [HasDyadicShellDecay, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)) |> fun ht => Metric.tendsto_atTop.mp ht ε hε
    let K₀ := max (2 ^ 128) (2 ^ (6 * M₀))
    refine ⟨K₀, fun K hK => ?_⟩
    have hK_128 : 2 ^ 128 ≤ K := le_trans (le_max_left _ _) hK
    have hK_6M : 2 ^ (6 * M₀) ≤ K := le_trans (le_max_right _ _) hK
    have hM0_le : M₀ ≤ 2 ^ (Nat.log 2 K / 6 + 4) := by
      have hv : 6 * M₀ ≤ Nat.log 2 K :=
        (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hK_6M
      have hM_div : M₀ ≤ Nat.log 2 K / 6 + 4 := by omega
      exact le_trans hM_div (Nat.lt_pow_self (by decide : 1 < 2)).le
    have hm0 := hM₀ (2 ^ (Nat.log 2 K / 6 + 4)) hM0_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm0
    have hb := hshell K hK_128
    have hrew : (2 : ℝ) ^ (-((2 ^ (Nat.log 2 K / 6 + 4) : ℕ) : ℝ)) =
        (1 / 2 : ℝ) ^ (2 ^ (Nat.log 2 K / 6 + 4)) := by
      rw [← Real.rpow_natCast (1 / 2 : ℝ), one_div, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num)]
    rw [hrew] at hb
    have hnn : 0 ≤ dyadicShellDensity (collatzExceptionalSet f) K := by
      unfold dyadicShellDensity; positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact hb.trans_lt hm0
  have hnat0 : HasNaturalDensityZero (collatzExceptionalSet f) :=
    dyadic_shell_decay_implies_natural_density_zero (collatzExceptionalSet f) hdecay
  have hnat1 : HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMin n : ℝ))) := by
    have hP_eq : {n : ℕ | ¬ ¬ (1 ≤ n ∧ f n < (collatzOrbitMin n : ℝ))} = collatzExceptionalSet f := by
      ext n; simp [collatzExceptionalSet]
    unfold HasNatDensityOne
    rwa [hP_eq]
  exact ⟨hlog_id, hshell, hdecay, hnat0, hnat1⟩

end PostTaoBridge.LogPowerSubexpNaturalDensityRelay

/- APAF Bioinformatics | LogPowerSubexpNaturalDensityRelay.lean | Approved | 2026-12-06 -/
