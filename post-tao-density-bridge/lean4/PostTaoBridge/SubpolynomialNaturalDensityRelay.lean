/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.MultiLegRelayExponentialHierarchy

/-!
# Campaign 9 Part 4: Unconditional Power-`ε` & Sub-Polynomial Natural Density `1`

Diagonalises `multileg_relay_dyadic_shell_exponential_hierarchy` to establish unconditional `Col_min(n) ≤ n^ε` (`∀ ε > 0`) and `(log log n)^(-1/32)` in Natural Density `1`.
-/

namespace PostTaoBridge.SubpolynomialNaturalDensityRelay

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SyracusePreExhaustionCoalescence
open PostTaoBridge.MultiLegKorecPreExhaustionRelay

/-! ## 4. Unconditional `∀ ε > 0`, `Col_min(n) ≤ n^ε` in Natural Density `1` -/

/-- **Principal Declaration 4 (`unconditional_collatz_power_eps_nat_density_one`):**
For every real `ε > 0`, establishes unconditionally (`0` `sorryAx`):
1. explicit exponential dyadic-shell decay `dyadicShellDensity (collatzExceptionalSet (fun n => (n : ℝ) ^ ε)) K ≤ 2^18 * 2^(-δ * K)`;
2. `HasDyadicShellDecay (collatzExceptionalSet (fun n => (n : ℝ) ^ ε))`;
3. `HasNaturalDensityZero (collatzExceptionalSet (fun n => (n : ℝ) ^ ε))`; and
4. `HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ (n : ℝ) ^ ε < (collatzOrbitMin n : ℝ)))`. -/
theorem unconditional_collatz_power_eps_nat_density_one (ε : ℝ) (hε : 0 < ε) :
    (∃ δ : ℝ, 0 < δ ∧
      ∀ K : ℕ, dyadicShellDensity (collatzExceptionalSet (fun n => (n : ℝ) ^ ε)) K ≤
        (2 ^ 18 : ℝ) * (2 : ℝ) ^ (-δ * (K : ℝ))) ∧
    HasDyadicShellDecay (collatzExceptionalSet (fun n => (n : ℝ) ^ ε)) ∧
    HasNaturalDensityZero (collatzExceptionalSet (fun n => (n : ℝ) ^ ε)) ∧
    HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ (n : ℝ) ^ ε < (collatzOrbitMin n : ℝ))) := by
  have htend : Filter.Tendsto (fun r : ℕ => (9 / 10 : ℝ) ^ (r + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (Filter.tendsto_add_atTop_nat 1)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨r, hr⟩ := htend ε hε
  have hθ_le : (9 / 10 : ℝ) ^ (r + 1) ≤ ε := by
    have hdist := hr r le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact hdist.le
  let δ : ℝ := 1 / (2 ^ (4 ^ (r + 2)) : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hshell : ∀ K : ℕ,
      dyadicShellDensity (collatzExceptionalSet (fun n => (n : ℝ) ^ ε)) K ≤
        (2 ^ 18 : ℝ) * (2 : ℝ) ^ (-δ * (K : ℝ)) := by
    intro K
    have hsub : dyadicShell (collatzExceptionalSet (fun n => (n : ℝ) ^ ε)) K ⊆
        dyadicShell (collatzExceptionalSet (fun n => (n : ℝ) ^ ((9 / 10 : ℝ) ^ (r + 1)))) K := by
      intro n hn
      rw [dyadicShell, Finset.mem_filter] at hn ⊢
      refine ⟨hn.1, hn.2.1, ?_⟩
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.2.1
      have hpow_le : (n : ℝ) ^ ((9 / 10 : ℝ) ^ (r + 1)) ≤ (n : ℝ) ^ ε :=
        Real.rpow_le_rpow_of_exponent_le hn1 hθ_le
      exact lt_of_le_of_lt hpow_le hn.2.2
    have hdens_le : dyadicShellDensity (collatzExceptionalSet (fun n => (n : ℝ) ^ ε)) K ≤
        dyadicShellDensity (collatzExceptionalSet (fun n => (n : ℝ) ^ ((9 / 10 : ℝ) ^ (r + 1)))) K := by
      unfold dyadicShellDensity
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
    have hhier := multileg_relay_dyadic_shell_exponential_hierarchy r K
    have hexp_eq : -(K : ℝ) / (2 ^ (4 ^ (r + 2)) : ℝ) = -δ * (K : ℝ) := by dsimp [δ]; ring
    rw [hexp_eq] at hhier
    exact hdens_le.trans hhier
  let P : ℕ → Prop := fun n => ¬ (1 ≤ n ∧ (n : ℝ) ^ ε < (collatzOrbitMin n : ℝ))
  have hP_eq : {n : ℕ | ¬ P n} = collatzExceptionalSet (fun n => (n : ℝ) ^ ε) := by
    ext n; simp [P, collatzExceptionalSet]
  have hdich := lock_b_post_exhaustion_decay_dichotomy.1 P (2 ^ 18 : ℝ) δ 0 (by positivity) hδ_pos
    (fun k _ => by rw [hP_eq]; exact hshell k)
  rw [hP_eq] at hdich
  have hnat0 : HasNaturalDensityZero (collatzExceptionalSet (fun n => (n : ℝ) ^ ε)) := by
    simpa [HasNatDensityOne, hP_eq] using hdich.2
  exact ⟨⟨δ, hδ_pos, hshell⟩, hdich.1, hnat0, hdich.2⟩

/-! ## 5. Sub-Polynomial Natural Density `1`: `n ^ ((log (log n)) ^ (-1 / 32))` -/

lemma real_log_two_lt_one : Real.log 2 < 1 := by
  have h1 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
  linarith

lemma real_log_two_ge_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at h1
  linarith

lemma rpow_neg_one_thirtysecond_lower (r : ℕ) (x : ℝ)
    (hx1 : 1 ≤ x) (hx_le : x ≤ (2 : ℝ) ^ (4 * (r + 1))) :
    (9 / 10 : ℝ) ^ (r + 1) ≤ x ^ (-(1 / 32 : ℝ)) := by
  have h910_8 : (9 / 10 : ℝ) ^ 8 ≤ (1 / 2 : ℝ) := by norm_num
  have hx_rpow : ((2 : ℝ) ^ (4 * (r + 1))) ^ (-(1 / 32 : ℝ)) ≤ x ^ (-(1 / 32 : ℝ)) := by
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (4 * (r + 1))),
      Real.rpow_neg (by linarith : 0 ≤ x)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith : 0 < x) _)
      (Real.rpow_le_rpow (by linarith : 0 ≤ x) hx_le (by norm_num))
  have hpow_eq : ((2 : ℝ) ^ (4 * (r + 1))) ^ (-(1 / 32 : ℝ)) = ((1 / 2 : ℝ) ^ (r + 1)) ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num)]
    have h12 : (1 / 2 : ℝ) ^ (r + 1) = (2 : ℝ) ^ (-((r + 1 : ℕ) : ℝ)) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ), Real.rpow_neg (by norm_num)]
    rw [h12, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  have h910_cmp : ((9 / 10 : ℝ) ^ (r + 1)) ^ 8 ≤ (1 / 2 : ℝ) ^ (r + 1) := by
    calc ((9 / 10 : ℝ) ^ (r + 1)) ^ 8 = ((9 / 10 : ℝ) ^ 8) ^ (r + 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (1 / 2 : ℝ) ^ (r + 1) := pow_le_pow_left₀ (by positivity) h910_8 _
  have h910_rpow : (9 / 10 : ℝ) ^ (r + 1) ≤ ((1 / 2 : ℝ) ^ (r + 1)) ^ (1 / 8 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) h910_cmp (by norm_num : (0 : ℝ) ≤ 1 / 8)
    have h2 : (((9 / 10 : ℝ) ^ (r + 1)) ^ 8) ^ (1 / 8 : ℝ) = (9 / 10 : ℝ) ^ (r + 1) := by
      rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [h2] at h1
  linarith [hx_rpow, hpow_eq, h910_rpow]

lemma real_exp_one_lt_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    have := Real.add_one_le_exp (-1 / 2 : ℝ)
    linarith
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
    rw [mul_inv_cancel₀ hpos.ne'] at hmul
    linarith
  have h3 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  have hpos0 : 0 ≤ Real.exp (1 / 2) := (Real.exp_pos _).le
  nlinarith

lemma real_log_two_le_four_fifths : Real.log 2 ≤ 4 / 5 := by
  have h1 : (6 / 5 : ℝ) ≤ Real.exp (1 / 5) := by
    have := Real.add_one_le_exp (1 / 5 : ℝ)
    linarith
  have h2 : (2 : ℝ) ≤ (6 / 5 : ℝ) ^ 4 := by norm_num
  have h3 : (6 / 5 : ℝ) ^ 4 ≤ (Real.exp (1 / 5)) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) h1 4
  have h4 : (Real.exp (1 / 5)) ^ 4 = Real.exp (4 / 5) := by
    rw [← Real.exp_nat_mul]; norm_num
  have hlog := Real.log_le_log (by norm_num) (h2.trans (h3.trans_eq h4))
  rwa [Real.log_exp] at hlog

private lemma sub_one_le_pow_sub_two (k : ℕ) (hk : 12 ≤ k) : k - 1 ≤ 2 ^ (k - 2) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ', Nat.two_mul]
    omega

/-- **Principal Declaration 5 (`unconditional_collatz_subpolynomial_loglog_nat_density_one`):**
Diagonalises `multileg_relay_dyadic_shell_exponential_hierarchy` with leg schedule
`r(K) = Nat.log 2 (Nat.log 2 K) / 2 - 3` to prove unconditional strict Natural Density `1`
(`HasDyadicShellDecay`, `HasNaturalDensityZero`, `HasNatDensityOne`) at the sub-polynomial orbit
threshold `(n : ℝ) ^ ((Real.log (Real.log (n : ℝ))) ^ (-(1 / 32 : ℝ)))`. -/
theorem unconditional_collatz_subpolynomial_loglog_nat_density_one :
    let f : ℕ → ℝ := fun n => (n : ℝ) ^ ((Real.log (Real.log (n : ℝ))) ^ (-(1 / 32 : ℝ)))
    HasDyadicShellDecay (collatzExceptionalSet f) ∧
    HasNaturalDensityZero (collatzExceptionalSet f) ∧
    HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMin n : ℝ))) := by
  intro f
  let E_sub := collatzExceptionalSet f
  have hbound : ∀ K : ℕ, 2 ^ (2 ^ 12) ≤ K →
      let u := Nat.log 2 (Nat.log 2 K)
      let r := u / 2 - 3
      dyadicShellDensity E_sub K ≤ (2 ^ 18 : ℝ) * (2 : ℝ) ^ (-((2 ^ (u - 1) : ℕ) : ℝ)) := by
    intro K hK u r
    have hK_ge16 : 16 ≤ K := by
      have h1 : 16 ≤ 2 ^ 12 := by decide
      have h2 : 2 ^ 12 < 2 ^ (2 ^ 12) := Nat.lt_pow_self (by decide : 1 < 2)
      exact le_trans (le_trans h1 h2.le) hK
    have hlogK_ge : 2 ^ 12 ≤ Nat.log 2 K :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hK
    have hu_ge12 : 12 ≤ u :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hlogK_ge
    have h4r_ge : u + 2 ≤ 4 * (r + 1) := by dsimp [r]; omega
    have hsub : dyadicShell E_sub K ⊆
        dyadicShell (collatzExceptionalSet (fun n => (n : ℝ) ^ ((9 / 10 : ℝ) ^ (r + 1)))) K := by
      intro n hn
      rw [dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn ⊢
      rcases hn with ⟨⟨hn_lo, hn_hi⟩, hn1, hn_exc⟩
      refine ⟨⟨hn_lo, hn_hi⟩, hn1, ?_⟩
      have hK_le : (2 : ℝ) ^ 16 ≤ (2 : ℝ) ^ K := by
        exact_mod_cast Nat.pow_le_pow_right (by decide) hK_ge16
      have hn_ge2_16 : (2 ^ 16 : ℝ) ≤ (n : ℝ) := le_trans hK_le (by exact_mod_cast hn_lo)
      have hlogn_ge : Real.exp 1 ≤ Real.log (n : ℝ) := by
        have hlog2p : Real.log (2 ^ 16 : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by positivity) hn_ge2_16
        rw [Real.log_pow] at hlog2p
        norm_num at hlog2p
        linarith [real_log_two_ge_half, hlog2p, real_exp_one_lt_four]
      have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hlogn_ge
      have hloglog_ge1 : 1 ≤ Real.log (Real.log (n : ℝ)) := by
        have := Real.log_le_log (Real.exp_pos 1) hlogn_ge
        simpa using this
      have hlogn_lt : Real.log (n : ℝ) ≤ (K : ℝ) := by
        have hn_ltR : (n : ℝ) < (2 : ℝ) ^ (K + 1) := by exact_mod_cast hn_hi
        have hln : Real.log (n : ℝ) < ((K + 1 : ℕ) : ℝ) * Real.log 2 := by
          have := Real.log_lt_log (by exact_mod_cast (by omega : 0 < n)) hn_ltR
          rwa [Real.log_pow] at this
        have hK_R : (16 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge16
        have hK_prod : ((K + 1 : ℕ) : ℝ) * Real.log 2 ≤ (K : ℝ) := by
          calc ((K + 1 : ℕ) : ℝ) * Real.log 2
              ≤ ((K : ℝ) + 1) * (4 / 5 : ℝ) := by
                push_cast
                exact mul_le_mul_of_nonneg_left real_log_two_le_four_fifths (by linarith)
            _ ≤ (K : ℝ) := by linarith
        linarith
      have hloglog_le : Real.log (Real.log (n : ℝ)) ≤ (2 : ℝ) ^ (4 * (r + 1)) := by
        have hlogK_lt : Real.log (Real.log (n : ℝ)) ≤ ((Nat.log 2 K + 1 : ℕ) : ℝ) := by
          have hK_lt : (K : ℝ) < (2 : ℝ) ^ (Nat.log 2 K + 1) := by
            exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) K
          have hln := Real.log_le_log hlogn_pos (hlogn_lt.trans hK_lt.le)
          rw [Real.log_pow] at hln
          have hmul : ((Nat.log 2 K + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((Nat.log 2 K + 1 : ℕ) : ℝ) := by
            nlinarith [real_log_two_lt_one, show (0 : ℝ) ≤ ((Nat.log 2 K + 1 : ℕ) : ℝ) by positivity]
          exact hln.trans hmul
        have hlogK1_le_2u2 : Nat.log 2 K + 1 ≤ 2 ^ (u + 2) := by
          have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.log 2 K)
          have hpow : 2 ^ (u + 1) ≤ 2 ^ (u + 2) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
          exact le_trans hlt hpow
        have h2u2_le : 2 ^ (u + 2) ≤ 2 ^ (4 * (r + 1)) := Nat.pow_le_pow_right (by decide) h4r_ge
        exact hlogK_lt.trans (by exact_mod_cast le_trans hlogK1_le_2u2 h2u2_le)
      have hθ_le := rpow_neg_one_thirtysecond_lower r (Real.log (Real.log (n : ℝ))) hloglog_ge1 hloglog_le
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hf_ge : (n : ℝ) ^ ((9 / 10 : ℝ) ^ (r + 1)) ≤ f n :=
        Real.rpow_le_rpow_of_exponent_le hn1R hθ_le
      exact lt_of_le_of_lt hf_ge hn_exc
    have hdens_le : dyadicShellDensity E_sub K ≤
        dyadicShellDensity (collatzExceptionalSet (fun n => (n : ℝ) ^ ((9 / 10 : ℝ) ^ (r + 1)))) K := by
      unfold dyadicShellDensity
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
    have hhier := multileg_relay_dyadic_shell_exponential_hierarchy r K
    have h4r2_le : 4 ^ (r + 2) ≤ 2 ^ (u - 2) := by
      have h4eq : 4 ^ (r + 2) = 2 ^ (2 * (r + 2)) := by
        calc 4 ^ (r + 2) = (2 ^ 2) ^ (r + 2) := by norm_num
          _ = 2 ^ (2 * (r + 2)) := by rw [← pow_mul]
      rw [h4eq]
      exact Nat.pow_le_pow_right (by decide) (by dsimp [r]; omega)
    have h2u2_div4 : 2 ^ (u - 2) ≤ Nat.log 2 K / 4 := by
      have h2u_le : 2 ^ u ≤ Nat.log 2 K := Nat.pow_log_le_self 2 (by omega)
      have h4div : 2 ^ (u - 2) = 2 ^ u / 4 := by
        conv_rhs => rw [show u = (u - 2) + 2 by omega, pow_add, show (2 ^ 2 : ℕ) = 4 by decide]
        exact (Nat.mul_div_cancel (2 ^ (u - 2)) (by decide : 0 < 4)).symm
      rw [h4div]
      exact Nat.div_le_div_right h2u_le
    have hmul_le : 2 ^ (u - 1) * 2 ^ (4 ^ (r + 2)) ≤ K := by
      have h2_le_K : 2 ^ (Nat.log 2 K) ≤ K := Nat.pow_log_le_self 2 (by omega)
      have h1 : 4 ^ (r + 2) ≤ Nat.log 2 K / 4 := le_trans h4r2_le h2u2_div4
      have h2_u1 : u - 1 ≤ 2 ^ (u - 2) := sub_one_le_pow_sub_two u hu_ge12
      have h3 : (u - 1) + 4 ^ (r + 2) ≤ Nat.log 2 K := by
        have : u - 1 ≤ Nat.log 2 K / 4 := le_trans h2_u1 h2u2_div4
        omega
      calc 2 ^ (u - 1) * 2 ^ (4 ^ (r + 2)) = 2 ^ ((u - 1) + 4 ^ (r + 2)) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (Nat.log 2 K) := Nat.pow_le_pow_right (by decide) h3
        _ ≤ K := h2_le_K
    have hK_div_ge : ((2 ^ (u - 1) : ℕ) : ℝ) ≤ (K : ℝ) / (2 ^ (4 ^ (r + 2)) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast hmul_le
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show -(K : ℝ) / (2 ^ (4 ^ (r + 2)) : ℝ) ≤ -((2 ^ (u - 1) : ℕ) : ℝ) by
        rw [neg_div]
        exact neg_le_neg hK_div_ge)
    exact hdens_le.trans (hhier.trans (mul_le_mul_of_nonneg_left hpow (by positivity)))
  have hdecay : HasDyadicShellDecay E_sub := by
    rw [HasDyadicShellDecay, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) |>.const_mul (2 ^ 18 : ℝ)) |>
      fun ht => Metric.tendsto_atTop.mp ht ε (by simpa using hε)
    let u₀ := max 12 (Nat.log 2 M₀ + 2)
    let K₀ := 2 ^ (2 ^ u₀)
    refine ⟨K₀, fun K hK => ?_⟩
    have hK_ge12 : 2 ^ (2 ^ 12) ≤ K := by
      have h1 : 2 ^ 12 ≤ 2 ^ u₀ := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
      exact le_trans (Nat.pow_le_pow_right (by decide) h1) hK
    have hb := hbound K hK_ge12
    dsimp only at hb
    have hlogK_ge : 2 ^ u₀ ≤ Nat.log 2 K :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by
        have : 1 ≤ 2 ^ (2 ^ 12) := Nat.one_le_pow _ _ (by decide)
        omega)).mpr hK
    have hu_ge : u₀ ≤ Nat.log 2 (Nat.log 2 K) :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by
        have : 1 ≤ 2 ^ u₀ := Nat.one_le_pow _ _ (by decide)
        omega)).mpr hlogK_ge
    have h2u_ge_M0 : M₀ ≤ 2 ^ (Nat.log 2 (Nat.log 2 K) - 1) := by
      have hlt : M₀ < 2 ^ (Nat.log 2 M₀ + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M₀
      have hle : Nat.log 2 M₀ + 1 ≤ Nat.log 2 (Nat.log 2 K) - 1 := by
        have := le_trans (le_max_right 12 (Nat.log 2 M₀ + 2)) hu_ge
        omega
      exact le_trans hlt.le (Nat.pow_le_pow_right (by decide) hle)
    have hm0 := hM₀ (2 ^ (Nat.log 2 (Nat.log 2 K) - 1)) h2u_ge_M0
    rw [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg (by positivity)] at hm0
    have hrew : (2 ^ 18 : ℝ) * (2 : ℝ) ^ (-((2 ^ (Nat.log 2 (Nat.log 2 K) - 1) : ℕ) : ℝ)) =
        (2 ^ 18 : ℝ) * (1 / 2 : ℝ) ^ (2 ^ (Nat.log 2 (Nat.log 2 K) - 1)) := by
      congr 1
      rw [← Real.rpow_natCast (1 / 2 : ℝ), one_div, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num)]
    rw [hrew] at hb
    have hnn : 0 ≤ dyadicShellDensity E_sub K := by unfold dyadicShellDensity; positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact (hb.trans_lt hm0)
  have hnat0 : HasNaturalDensityZero E_sub :=
    dyadic_shell_decay_implies_natural_density_zero E_sub hdecay
  have hnat1 : HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMin n : ℝ))) := by
    have hP_eq : {n : ℕ | ¬ ¬ (1 ≤ n ∧ f n < (collatzOrbitMin n : ℝ))} = E_sub := by
      ext n; simp [E_sub, collatzExceptionalSet]
    unfold HasNatDensityOne
    rwa [hP_eq]
  exact ⟨hdecay, hnat0, hnat1⟩

end PostTaoBridge.SubpolynomialNaturalDensityRelay

/- APAF Bioinformatics | SubpolynomialNaturalDensityRelay.lean | Approved | 2026-12-06 -/
