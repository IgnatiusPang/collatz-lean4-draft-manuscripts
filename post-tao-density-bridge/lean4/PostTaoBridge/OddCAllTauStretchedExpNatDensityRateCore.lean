/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.QuantitativeErgodicNaturalDensityRateCore
import PostTaoBridge.OddCFixedFloorCheckpointCore

/-!
# Odd-`c` All-`τ` Stretched-Exponential Finite-`N` Natural-Density Rates (`PT #302`)

Generalises `PT #240` Tier 2 (`τ = 63/64`) to **every** `τ ∈ (0, 1)` across **every odd `c ≥ 1`
with `3 ∤ c`**, with **zero dependence on `PT #298`** (`AllLevelTwistedFourierDecay`), zero
`sorryAx`, zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides:

1. **`allTauShellThreshold c τ`:** explicit finite shell threshold `K₀(c, τ) ≥ 16`.
2. **`unconditional_odd_c_subexp_all_tau_stretched_finite_N_rate`:** for every odd `c ≥ 1`
   (`3 ∤ c`) and `τ ∈ (0, 1)`, letting `f_τ(n) = exp((log n)^τ)` and `E = collatzExceptionalSetC c f_τ`:
   - `∀ K ≥ K₀, dyadicShellDensity E K ≤ 2 ^ (-(K : ℝ) ^ (τ / 2))`,
   - `HasDyadicShellDecay E`, `HasNaturalDensityZero E`, `HasNatDensityOne ...`,
   - `∀ N ≥ 2 ^ (2 * K₀), natDensity E N ≤ 3 * 2 ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2))`.
3. **Specialisations (`τ = 1/2`, `τ = 1/4`):** crisp corollaries upgrading `PT #256` and `PT #300`
   at `τ = 1/4` from `C_eff / (log N)^(1/576)` to `3 * 2 ^ (-⌊log₂ N / 2⌋^(1/8))`.
4. **Dominance theorems:**
   - `all_tau_stretched_exp_dominates_pt237` (vs. `3 * 2 ^ (-⌊log₂ log₂ N⌋^2)`),
   - `all_tau_stretched_exp_dominates_polylog_rate` (vs. `C_eff / (log N)^η`),
   - `exp_log_pow_tau_dominates_pt237_threshold` (`exp(2^30 (log log n)^2) ≤ exp((log n)^τ)` eventually).
5. **Principal declaration `#302`:** `odd_c_all_tau_stretched_exp_nat_density_rate_core`
   (including `3x + 5` trap-cycle witnesses `{1, 5, 19, 23}` and `collatz_conjecture_closed = false`).

Scope: standalone analytic number theory theorem for `3x + c` (`c` odd, `3 ∤ c`); `c = 3` is
excluded by `hc3 : c % 3 ≠ 0`, `5x + 1` is excluded by slope `3`, and this module does **not**
close the Collatz conjecture (`collatz_conjecture_closed = false`).
-/

namespace PostTaoBridge.OddCAllTauStretchedExpNatDensityRateCore

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.QuantitativeErgodicNaturalDensityRateCore
open PostTaoBridge.OddCFixedFloorCheckpointCore

/-! ## 1. Elementary Logarithm, Power, & Shell-Absorption Helpers -/

private lemma at_log_two_bounds : (1 / 2 : ℝ) < Real.log 2 ∧ Real.log 2 < 1 :=
  ⟨real_log_two_ge_half, real_log_two_lt_one⟩

private lemma at_log_16_gt_two : (2 : ℝ) < Real.log 16 := by
  rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
  norm_num; linarith [at_log_two_bounds.1]

private lemma at_log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hα]
  linarith

private lemma at_log_sq_le_rpow {x α : ℝ} (hx : 1 ≤ x) (hα : 0 < α) :
    (Real.log x) ^ 2 ≤ (4 / α ^ 2) * x ^ α := by
  have hx_pos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ x ^ (α / 2) / (α / 2) := at_log_le_rpow_div hx_pos (by linarith)
  have hsq : (Real.log x) ^ 2 ≤ (x ^ (α / 2) / (α / 2)) ^ 2 :=
    pow_le_pow_left₀ hlog_nn h1 2
  have hrw : (x ^ (α / 2) / (α / 2)) ^ 2 = (4 / α ^ 2) * x ^ α := by
    rw [div_pow, ← Real.rpow_natCast (x ^ (α / 2)) 2, ← Real.rpow_mul hx_pos.le]
    have hexp : α / 2 * ((2 : ℕ) : ℝ) = α := by push_cast; ring
    rw [hexp]; ring
  exact hsq.trans_eq hrw

private lemma at_exp_tenth_le_ten_ninths : Real.exp (1 / 10 : ℝ) ≤ (10 / 9 : ℝ) := by
  have h1 : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
  rw [Real.exp_neg] at h1
  have hpos : 0 < Real.exp (1 / 10 : ℝ) := Real.exp_pos _
  have hmul : (9 / 10 : ℝ) * Real.exp (1 / 10 : ℝ) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1 hpos.le
    rwa [inv_mul_cancel₀ hpos.ne'] at this
  linarith

private lemma at_nine_ten_guard {K m₀ : ℕ} (hK : 1 ≤ K) (hm₀ : 1 ≤ m₀) :
    let r : ℕ := Nat.ceil (10 * Real.log (K : ℝ))
    9 ^ (r + 1) * K ≤ 10 ^ (r + 1) * m₀ := by
  intro r
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hlog_le : Real.log (K : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / 10 := by
    have hc : 10 * Real.log (K : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
    push_cast; linarith
  have hK_le_ratio : (K : ℝ) ≤ (10 / 9 : ℝ) ^ (r + 1) := by
    calc (K : ℝ) = Real.exp (Real.log (K : ℝ)) := (Real.exp_log hK_pos).symm
      _ ≤ Real.exp (((r + 1 : ℕ) : ℝ) / 10) := Real.exp_le_exp.mpr hlog_le
      _ = (Real.exp (1 / 10 : ℝ)) ^ (r + 1) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (10 / 9 : ℝ) ^ (r + 1) :=
          pow_le_pow_left₀ (Real.exp_pos _).le at_exp_tenth_le_ten_ninths (r + 1)
  have hr : ((9 ^ (r + 1) : ℕ) : ℝ) * (K : ℝ) ≤ ((10 ^ (r + 1) : ℕ) : ℝ) * (m₀ : ℝ) := by
    rw [div_pow] at hK_le_ratio
    have hpos9 : (0 : ℝ) < (9 : ℝ) ^ (r + 1) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hK_le_ratio hpos9.le
    rw [mul_div_cancel₀ _ hpos9.ne'] at h1
    have hm1 : (1 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀
    push_cast
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 10) (r + 1)]
  exact_mod_cast hr

private lemma at_odd_c_shell_subset_fixed_floor {c m₀ K : ℕ} {f : ℕ → ℝ}
    (hle : ∀ n : ℕ, 2 ^ K ≤ n → n < 2 ^ (K + 1) → ((2 ^ m₀ : ℕ) : ℝ) ≤ f n) :
    dyadicShell (collatzExceptionalSetC c f) K ⊆
      dyadicShell (collatzExceptionalSetC c (fun _ => ((2 ^ m₀ : ℕ) : ℝ))) K := by
  intro n hn
  rw [dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn ⊢
  exact ⟨hn.1, hn.2.1, lt_of_le_of_lt (hle n hn.1.1 hn.1.2) hn.2.2⟩

private lemma at_two_pow_m0_le_exp_log_rpow {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {m₀ K n : ℕ} (hK : 1 ≤ K) (hm₀_ub : (m₀ : ℝ) ≤ (K : ℝ) ^ τ) (hn_lo : 2 ^ K ≤ n) :
    ((2 ^ m₀ : ℕ) : ℝ) ≤ Real.exp ((Real.log (n : ℝ)) ^ τ) := by
  have ⟨hl2_gt, hl2_lt⟩ := at_log_two_bounds
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hlog2_le : Real.log 2 ≤ (Real.log 2) ^ τ := by
    conv_lhs => rw [← Real.rpow_one (Real.log 2)]
    exact Real.rpow_le_rpow_of_exponent_ge hlog2_pos hl2_lt.le hτ1.le
  have hlogn : (K : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)
      (by exact_mod_cast hn_lo : (2 : ℝ) ^ K ≤ (n : ℝ))
    rwa [Real.log_pow] at h
  have hexp : (m₀ : ℝ) * Real.log 2 ≤ (Real.log (n : ℝ)) ^ τ := by
    calc (m₀ : ℝ) * Real.log 2
        ≤ (K : ℝ) ^ τ * Real.log 2 := mul_le_mul_of_nonneg_right hm₀_ub hlog2_pos.le
      _ ≤ (K : ℝ) ^ τ * (Real.log 2) ^ τ :=
          mul_le_mul_of_nonneg_left hlog2_le (Real.rpow_nonneg hK_nn τ)
      _ = ((K : ℝ) * Real.log 2) ^ τ := (Real.mul_rpow hK_nn hlog2_pos.le).symm
      _ ≤ (Real.log (n : ℝ)) ^ τ :=
          Real.rpow_le_rpow (by positivity) hlogn hτ0.le
  calc ((2 ^ m₀ : ℕ) : ℝ) = Real.exp ((m₀ : ℝ) * Real.log 2) := by
        rw [show ((2 ^ m₀ : ℕ) : ℝ) = (2 : ℝ) ^ (m₀ : ℕ) by push_cast; rfl,
          ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
        congr 1; ring
    _ ≤ Real.exp ((Real.log (n : ℝ)) ^ τ) := Real.exp_le_exp.mpr hexp

private lemma at_prefactor_bound {τ : ℝ} (hτ0 : 0 < τ) {K : ℕ}
    (hK16 : 16 ≤ K) (hK_pref : (12416 : ℝ) / τ ^ 2 ≤ (K : ℝ) ^ (τ / 4)) :
    let r : ℕ := Nat.ceil (10 * Real.log (K : ℝ))
    4 * ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1) ≤
      (2 : ℝ) ^ ((K : ℝ) ^ (τ / 2)) := by
  intro r
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hK_ge16 : (16 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK16
  have hlogK_ge2 : (2 : ℝ) ≤ Real.log (K : ℝ) :=
    at_log_16_gt_two.le.trans (Real.log_le_log (by norm_num) hK_ge16)
  have hbase_le : (2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2 ≤ (K : ℝ) ^ (8 : ℕ) := by
    have h215 : (2 ^ 15 : ℝ) ≤ (K : ℝ) ^ (4 : ℕ) := by
      calc (2 ^ 15 : ℝ) ≤ (16 : ℝ) ^ (4 : ℕ) := by norm_num
        _ ≤ (K : ℝ) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hK_ge16 4
    have hK1 : ((K + 1 : ℕ) : ℝ) ≤ (K : ℝ) ^ (2 : ℕ) := by push_cast; nlinarith
    have hK1_sq : ((K + 1 : ℕ) : ℝ) ^ 2 ≤ (K : ℝ) ^ (4 : ℕ) := by
      calc ((K + 1 : ℕ) : ℝ) ^ 2 ≤ ((K : ℝ) ^ (2 : ℕ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hK1 2
        _ = (K : ℝ) ^ (4 : ℕ) := by ring
    calc (2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2
        ≤ (K : ℝ) ^ (4 : ℕ) * (K : ℝ) ^ (4 : ℕ) := mul_le_mul h215 hK1_sq (by positivity) (by positivity)
      _ = (K : ℝ) ^ (8 : ℕ) := by ring
  have htot_le : 4 * ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1) ≤
      (K : ℝ) ^ (1 + 8 * (r + 1)) := by
    have hpw := pow_le_pow_left₀ (by positivity) hbase_le (r + 1)
    rw [← pow_mul] at hpw
    have h4 : (4 : ℝ) ≤ (K : ℝ) := by linarith
    rw [show 1 + 8 * (r + 1) = 8 * (r + 1) + 1 by omega, pow_succ (K : ℝ)]
    have hm := mul_le_mul hpw h4 (by norm_num : (0 : ℝ) ≤ 4) (by positivity)
    linarith
  have hr_ub : ((r + 1 : ℕ) : ℝ) ≤ 12 * Real.log (K : ℝ) := by
    have hc : (r : ℝ) ≤ 10 * Real.log (K : ℝ) + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    push_cast; linarith
  have hexp_le : ((1 + 8 * (r + 1) : ℕ) : ℝ) * Real.log (K : ℝ) ≤ (K : ℝ) ^ (τ / 2) * Real.log 2 := by
    have h1 : ((1 + 8 * (r + 1) : ℕ) : ℝ) * Real.log (K : ℝ) ≤ 97 * (Real.log (K : ℝ)) ^ 2 := by
      push_cast at hr_ub ⊢; nlinarith
    have hlog_sq : (Real.log (K : ℝ)) ^ 2 ≤ (64 / τ ^ 2) * (K : ℝ) ^ (τ / 4) := by
      have h := at_log_sq_le_rpow (by linarith : (1 : ℝ) ≤ (K : ℝ)) (by linarith : 0 < τ / 4)
      have heq : (4 : ℝ) / (τ / 4) ^ 2 = 64 / τ ^ 2 := by field_simp; ring
      rwa [heq] at h
    have hsplit : (K : ℝ) ^ (τ / 2) = (K : ℝ) ^ (τ / 4) * (K : ℝ) ^ (τ / 4) := by
      rw [← Real.rpow_add hK_pos]; congr 1; ring
    have hK_t4_nn : 0 ≤ (K : ℝ) ^ (τ / 4) := Real.rpow_nonneg hK_pos.le _
    have hhalf : 97 * (Real.log (K : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) * (K : ℝ) ^ (τ / 2) := by
      rw [hsplit]
      calc 97 * (Real.log (K : ℝ)) ^ 2
          ≤ 97 * ((64 / τ ^ 2) * (K : ℝ) ^ (τ / 4)) := by linarith
        _ = (1 / 2 : ℝ) * ((12416 : ℝ) / τ ^ 2) * (K : ℝ) ^ (τ / 4) := by ring
        _ ≤ (1 / 2 : ℝ) * (K : ℝ) ^ (τ / 4) * (K : ℝ) ^ (τ / 4) := by
            have := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hK_pref (by norm_num : (0 : ℝ) ≤ 1 / 2)) hK_t4_nn
            linarith
        _ = (1 / 2 : ℝ) * ((K : ℝ) ^ (τ / 4) * (K : ℝ) ^ (τ / 4)) := by ring
    have hlog2 : (1 / 2 : ℝ) * (K : ℝ) ^ (τ / 2) ≤ (K : ℝ) ^ (τ / 2) * Real.log 2 := by
      have := mul_le_mul_of_nonneg_left at_log_two_bounds.1.le (Real.rpow_nonneg hK_pos.le (τ / 2))
      linarith
    exact h1.trans (hhalf.trans hlog2)
  calc 4 * ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1)
      ≤ (K : ℝ) ^ (1 + 8 * (r + 1)) := htot_le
    _ = Real.exp (((1 + 8 * (r + 1) : ℕ) : ℝ) * Real.log (K : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hK_pos]; congr 1; ring
    _ ≤ Real.exp ((K : ℝ) ^ (τ / 2) * Real.log 2) := Real.exp_le_exp.mpr hexp_le
    _ = (2 : ℝ) ^ ((K : ℝ) ^ (τ / 2)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring

private lemma at_nat_log_two_le_two_log {L : ℕ} (hL : 1 ≤ L) :
    (Nat.log 2 L : ℝ) ≤ 2 * Real.log (L : ℝ) := by
  have hpow : (2 : ℝ) ^ (Nat.log 2 L) ≤ (L : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 L)) hpow
  rw [Real.log_pow] at hlog
  nlinarith [at_log_two_bounds.1]

/-! ## 2. Explicit All-`τ` Shell Threshold & Principal Rate Theorem (`PT #302`) -/

/-- Explicit dyadic shell threshold `K₀(c, τ) ≥ 16` for `PT #302`. -/
noncomputable def allTauShellThreshold (c : ℕ) (τ : ℝ) : ℕ :=
  let m_req : ℕ := max 4096 (32 * (Nat.log 2 c + 5))
  max 16 (max (Nat.ceil (((m_req + 1 : ℕ) : ℝ) ^ (1 / τ)))
    (max (Nat.ceil ((2 ^ 18 : ℝ) ^ (2 / τ)))
      (Nat.ceil ((12416 / τ ^ 2 : ℝ) ^ (4 / τ)))))

lemma allTauShellThreshold_ge_16 (c : ℕ) (τ : ℝ) : 16 ≤ allTauShellThreshold c τ :=
  le_max_left _ _

/-- **All-`τ` Stretched-Exponential Odd-`c` Finite-`N` Natural-Density Rate (`PT #302`):**
Generalises `PT #240` Tier 2 (`τ = 63/64`) to every `τ ∈ (0, 1)` and every odd `c ≥ 1` (`3 ∤ c`)
with zero dependence on `PT #298`. -/
theorem unconditional_odd_c_subexp_all_tau_stretched_finite_N_rate
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    let f : ℕ → ℝ := fun n => Real.exp ((Real.log (n : ℝ)) ^ τ)
    let E := collatzExceptionalSetC c f
    let K₀ := allTauShellThreshold c τ
    16 ≤ K₀ ∧
      (∀ K : ℕ, K₀ ≤ K → dyadicShellDensity E K ≤ (2 : ℝ) ^ (-((K : ℝ) ^ (τ / 2)))) ∧
      HasDyadicShellDecay E ∧
      HasNaturalDensityZero E ∧
      HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMinC c n : ℝ))) ∧
      (∀ N : ℕ, 2 ^ (2 * K₀) ≤ N →
        natDensity E N ≤ 3 * (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2))) := by
  intro f E K₀
  set m_req : ℕ := max 4096 (32 * (Nat.log 2 c + 5))
  have hK0_16 : 16 ≤ K₀ := allTauShellThreshold_ge_16 c τ
  have hshell : ∀ K : ℕ, K₀ ≤ K → dyadicShellDensity E K ≤ (2 : ℝ) ^ (-((K : ℝ) ^ (τ / 2))) := by
    intro K hK
    have hK16 : 16 ≤ K := le_trans hK0_16 hK
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    have hK_mreq : (((m_req + 1 : ℕ) : ℝ)) ≤ (K : ℝ) ^ τ := by
      have hc1 : ((m_req + 1 : ℕ) : ℝ) ^ (1 / τ) ≤ (K : ℝ) :=
        (Nat.le_ceil _).trans (by
          exact_mod_cast (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hK)))
      have hp := Real.rpow_le_rpow (by positivity) hc1 hτ0.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hτ0.ne', Real.rpow_one] at hp
    have hK_dec : (2 ^ 18 : ℝ) ≤ (K : ℝ) ^ (τ / 2) := by
      have hc2 : (2 ^ 18 : ℝ) ^ (2 / τ) ≤ (K : ℝ) :=
        (Nat.le_ceil _).trans (by
          exact_mod_cast (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) hK))))
      have hp := Real.rpow_le_rpow (by positivity) hc2 (by linarith : 0 ≤ τ / 2)
      rwa [← Real.rpow_mul (by positivity),
        show (2 / τ) * (τ / 2) = 1 by field_simp, Real.rpow_one] at hp
    have hK_pref : (12416 : ℝ) / τ ^ 2 ≤ (K : ℝ) ^ (τ / 4) := by
      have hc3' : (12416 / τ ^ 2 : ℝ) ^ (4 / τ) ≤ (K : ℝ) :=
        (Nat.le_ceil _).trans (by
          exact_mod_cast (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) hK))))
      have hp := Real.rpow_le_rpow (by positivity) hc3' (by linarith : 0 ≤ τ / 4)
      rwa [← Real.rpow_mul (by positivity),
        show (4 / τ) * (τ / 4) = 1 by field_simp, Real.rpow_one] at hp
    set m₀ : ℕ := Nat.floor ((K : ℝ) ^ τ)
    set r : ℕ := Nat.ceil (10 * Real.log (K : ℝ))
    have hm₀_ge_req : m_req ≤ m₀ := by
      have hsub : (m_req : ℝ) ≤ (K : ℝ) ^ τ - 1 := by push_cast at hK_mreq; linarith
      have hfl : (K : ℝ) ^ τ - 1 < (m₀ : ℝ) := Nat.sub_one_lt_floor _
      exact_mod_cast (hsub.trans hfl.le)
    have hm₀_4096 : 4096 ≤ m₀ := le_trans (le_max_left _ _) hm₀_ge_req
    have hm₀_1 : 1 ≤ m₀ := by omega
    have hm₀_ub : (m₀ : ℝ) ≤ (K : ℝ) ^ τ := Nat.floor_le (Real.rpow_nonneg hK_nn τ)
    have hm₀_lb : (1 / 2 : ℝ) * (K : ℝ) ^ τ ≤ (m₀ : ℝ) := by
      have hfl : (K : ℝ) ^ τ - 1 < (m₀ : ℝ) := Nat.sub_one_lt_floor _
      have hge2 : (2 : ℝ) ≤ (K : ℝ) ^ τ := by
        have hm1 : (4096 : ℝ) ≤ (m_req : ℝ) := by exact_mod_cast (le_max_left 4096 _)
        push_cast at hK_mreq; linarith
      linarith
    have hc_m₀ : 16 * c ≤ 2 ^ (m₀ / 32) := by
      have hlog : Nat.log 2 c + 5 ≤ m₀ / 32 := by
        have := le_trans (le_max_right _ _) hm₀_ge_req; omega
      have hlt : c < 2 ^ (Nat.log 2 c + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) c
      calc 16 * c ≤ 2 ^ 4 * 2 ^ (Nat.log 2 c + 1) := Nat.mul_le_mul_left _ hlt.le
        _ = 2 ^ (Nat.log 2 c + 5) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ (m₀ / 32) := Nat.pow_le_pow_right (by decide) hlog
    have hguard : 9 ^ (r + 1) * K ≤ 10 ^ (r + 1) * m₀ := at_nine_ten_guard (by omega) hm₀_1
    have hsub := at_odd_c_shell_subset_fixed_floor (c := c) (m₀ := m₀) (K := K) (f := f)
      fun n hn_lo _ => at_two_pow_m0_le_exp_log_rpow hτ0 hτ1 (by omega) hm₀_ub hn_lo
    have hdens_sub : dyadicShellDensity E K ≤
        dyadicShellDensity (collatzExceptionalSetC c (fun _ => ((2 ^ m₀ : ℕ) : ℝ))) K := by
      unfold dyadicShellDensity
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
    have hlift := even_to_odd_fixed_floor_dyadic_lift_odd_c c m₀ K
      (((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1))
      ((2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ))) (by positivity) (by positivity)
      (fun m hmK => odd_fixed_floor_checkpoint_hierarchy_odd_c hc hc3 r K m₀ m
        hm₀_4096 hc_m₀ hmK (le_trans (Nat.mul_le_mul_left _ hmK) hguard))
    have hpref : 4 * ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1) ≤
        (2 : ℝ) ^ ((K : ℝ) ^ (τ / 2)) := at_prefactor_bound hτ0 hK16 hK_pref
    have hexp_le : (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ (-2 * (K : ℝ) ^ (τ / 2)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hsplit : (K : ℝ) ^ τ = (K : ℝ) ^ (τ / 2) * (K : ℝ) ^ (τ / 2) := by
        rw [← Real.rpow_add hK_pos]; congr 1; ring
      have hpos_t2 : 0 ≤ (K : ℝ) ^ (τ / 2) := Real.rpow_nonneg hK_pos.le _
      have hmul : 2 * ((2 ^ 16 : ℕ) : ℝ) * (K : ℝ) ^ (τ / 2) ≤ (m₀ : ℝ) := by
        rw [hsplit] at hm₀_lb
        have hstep := mul_le_mul_of_nonneg_right hK_dec hpos_t2
        push_cast; linarith
      rw [neg_div, show -2 * (K : ℝ) ^ (τ / 2) = -(2 * (K : ℝ) ^ (τ / 2)) by ring, neg_le_neg_iff]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((2 ^ 16 : ℕ) : ℝ))]
      linarith
    calc dyadicShellDensity E K
        ≤ 4 * ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1) *
            (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := hdens_sub.trans hlift
      _ ≤ (2 : ℝ) ^ ((K : ℝ) ^ (τ / 2)) * (2 : ℝ) ^ (-2 * (K : ℝ) ^ (τ / 2)) :=
          mul_le_mul hpref hexp_le (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (-((K : ℝ) ^ (τ / 2))) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  have hdec : HasDyadicShellDecay E := by
    rw [HasDyadicShellDecay, Metric.tendsto_atTop]; intro η hη
    have hl : Tendsto (fun K : ℕ => (2 : ℝ) ^ (-((K : ℝ) ^ (τ / 2)))) atTop (nhds 0) := by
      have hp : Tendsto (fun K : ℕ => (K : ℝ) ^ (τ / 2)) atTop atTop :=
        (tendsto_rpow_atTop (by linarith : (0 : ℝ) < τ / 2)).comp tendsto_natCast_atTop_atTop
      have he : Tendsto (fun x : ℝ => Real.exp (-(Real.log 2) * x)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg
            (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]) tendsto_id)
      exact (he.comp hp).congr fun K => by
        dsimp only [Function.comp_apply]
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hl η hη
    refine ⟨max K₀ K₁, fun K hK => ?_⟩
    have hnn : 0 ≤ dyadicShellDensity E K := by unfold dyadicShellDensity; positivity
    have h1 := hK₁ K (le_trans (le_max_right _ _) hK)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact (hshell K (le_trans (le_max_left _ _) hK)).trans_lt h1
  have hnat0 : HasNaturalDensityZero E := dyadic_shell_decay_implies_natural_density_zero E hdec
  have hnat1 : HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMinC c n : ℝ))) := by
    unfold HasNatDensityOne; convert hnat0 using 2; ext n; simp [collatzExceptionalSetC]
  refine ⟨hK0_16, hshell, hdec, hnat0, hnat1, fun N hN => ?_⟩
  set L := Nat.log 2 N
  have hL_ge : 2 * K₀ ≤ L := (Nat.le_log_iff_pow_le (by decide : 1 < 2)
    (ne_of_gt (lt_of_lt_of_le (Nat.pow_pos (by decide)) hN))).mpr hN
  have hq := quantitative_dyadic_shell_to_finite_natDensity_bound E K₀
    (fun K => (2 : ℝ) ^ (-((K : ℝ) ^ (τ / 2))))
    (fun _ => by positivity)
    (fun K₁ K₂ _ hle => Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (neg_le_neg (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hle) (by linarith))))
    hshell N hN
  have ht2 : (1 / 2 : ℝ) ^ (L - L / 2) ≤ (2 : ℝ) ^ (-(((L / 2 : ℕ) : ℝ) ^ (τ / 2))) := by
    rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_neg (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ?_)
    have hle1 : ((L / 2 : ℕ) : ℝ) ^ (τ / 2) ≤ ((L / 2 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((L / 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ L / 2 by omega)
      conv_rhs => rw [← Real.rpow_one ((L / 2 : ℕ) : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    exact hle1.trans (by exact_mod_cast (show L / 2 ≤ L - L / 2 by omega))
  linarith

/-! ## 3. Named Specialisations (`τ = 1/2`, `τ = 1/4`) & Dominance Theorems -/

/-- Specialisation at `τ = 1/2`: rate `3 * 2 ^ (-⌊log₂ N / 2⌋^(1/4))`. -/
theorem unconditional_odd_c_subexp_half_stretched_rate
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    let f : ℕ → ℝ := fun n => Real.exp ((Real.log (n : ℝ)) ^ (1 / 2 : ℝ))
    let E := collatzExceptionalSetC c f
    let K₀ := allTauShellThreshold c (1 / 2)
    16 ≤ K₀ ∧
      (∀ N : ℕ, 2 ^ (2 * K₀) ≤ N →
        natDensity E N ≤ 3 * (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))) := by
  have h := unconditional_odd_c_subexp_all_tau_stretched_finite_N_rate hc hc3
    (τ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨h.1, fun N hN => ?_⟩
  have hbd := h.2.2.2.2.2 N hN
  rwa [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hbd

/-- Specialisation at `τ = 1/4`: upgrades `PT #300`'s `C_eff / (log N)^(1/576)` to
`3 * 2 ^ (-⌊log₂ N / 2⌋^(1/8))`. -/
theorem unconditional_odd_c_subexp_quarter_stretched_rate
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    let f : ℕ → ℝ := fun n => Real.exp ((Real.log (n : ℝ)) ^ (1 / 4 : ℝ))
    let E := collatzExceptionalSetC c f
    let K₀ := allTauShellThreshold c (1 / 4)
    16 ≤ K₀ ∧
      (∀ N : ℕ, 2 ^ (2 * K₀) ≤ N →
        natDensity E N ≤ 3 * (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (1 / 8 : ℝ))) := by
  have h := unconditional_odd_c_subexp_all_tau_stretched_finite_N_rate hc hc3
    (τ := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨h.1, fun N hN => ?_⟩
  have hbd := h.2.2.2.2.2 N hN
  rwa [show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num] at hbd

/-- For every `τ > 0`, `PT #237`'s threshold `exp(2^30 * (log log n)^2)` lies below
`exp((log n)^τ)` eventually, recording why `PT #237` already dominated `PT #300`'s regime. -/
theorem exp_log_pow_tau_dominates_pt237_threshold {τ : ℝ} (hτ0 : 0 < τ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp ((2 ^ 30 : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2) ≤
        Real.exp ((Real.log (n : ℝ)) ^ τ) := by
  set M : ℕ := max 16 (Nat.ceil ((2 ^ 36 / τ ^ 2 : ℝ) ^ (2 / τ)))
  filter_upwards [Filter.eventually_atTop.mpr ⟨Nat.ceil (Real.exp (M : ℝ)), fun _ h => h⟩] with n hn
  refine Real.exp_le_exp.mpr ?_
  have hlogn_ge : (M : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp (M : ℝ) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  set u : ℝ := Real.log (n : ℝ)
  have hu1 : 1 ≤ u := le_trans (by exact_mod_cast (le_max_left 16 _) : (16 : ℝ) ≤ (M : ℝ)) hlogn_ge
    |> le_trans (by norm_num : (1 : ℝ) ≤ 16)
  have hu_pos : 0 < u := by linarith
  have hsq : (Real.log u) ^ 2 ≤ (64 / τ ^ 2) * u ^ (τ / 2) := by
    have h := at_log_sq_le_rpow hu1 (by linarith : 0 < τ / 2)
    have heq : (4 : ℝ) / (τ / 2) ^ 2 = 16 / τ ^ 2 := by field_simp; ring
    rw [heq] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (Real.rpow_nonneg hu_pos.le _))
  have hu_t2 : (2 ^ 36 : ℝ) / τ ^ 2 ≤ u ^ (τ / 2) := by
    have hM : Nat.ceil ((2 ^ 36 / τ ^ 2 : ℝ) ^ (2 / τ)) ≤ M := le_max_right 16 _
    have hc : (2 ^ 36 / τ ^ 2 : ℝ) ^ (2 / τ) ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hM)
    have hp := Real.rpow_le_rpow (by positivity) (hc.trans hlogn_ge) (by linarith : 0 ≤ τ / 2)
    rwa [← Real.rpow_mul (by positivity),
      show (2 / τ) * (τ / 2) = 1 by field_simp, Real.rpow_one] at hp
  have hsplit : u ^ τ = u ^ (τ / 2) * u ^ (τ / 2) := by
    rw [← Real.rpow_add hu_pos]; congr 1; ring
  calc (2 ^ 30 : ℝ) * (Real.log u) ^ 2
      ≤ (2 ^ 30 : ℝ) * ((64 / τ ^ 2) * u ^ (τ / 2)) := by
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = ((2 ^ 36 : ℝ) / τ ^ 2) * u ^ (τ / 2) := by ring
    _ ≤ u ^ (τ / 2) * u ^ (τ / 2) :=
        mul_le_mul_of_nonneg_right hu_t2 (Real.rpow_nonneg hu_pos.le _)
    _ = u ^ τ := hsplit.symm

/-- For every `τ > 0`, `PT #302`'s stretched-exponential rate `3 * 2 ^ (-⌊log₂ N / 2⌋^(τ/2))`
eventually dominates `PT #237`'s quasi-polylogarithmic rate `3 * 2 ^ (-⌊log₂ log₂ N⌋^2)`. -/
theorem all_tau_stretched_exp_dominates_pt237 {τ : ℝ} (hτ0 : 0 < τ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      3 * (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2)) ≤
        3 * (2 : ℝ) ^ (-(((Nat.log 2 (Nat.log 2 N)) ^ 2 : ℕ) : ℝ)) := by
  set M : ℕ := max 16 (Nat.ceil ((1024 / τ ^ 2 : ℝ) ^ (4 / τ)))
  filter_upwards [Filter.eventually_atTop.mpr ⟨2 ^ (2 * M), fun _ h => h⟩] with N hN
  refine mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ?_)) (by norm_num)
  set L := Nat.log 2 N
  set K := L / 2
  have hL_ge : 2 * M ≤ L := (Nat.le_log_iff_pow_le (by decide : 1 < 2)
    (ne_of_gt (lt_of_lt_of_le (Nat.pow_pos (by decide)) hN))).mpr hN
  have hK_geM : M ≤ K := by omega
  have hK16 : 16 ≤ K := le_trans (le_max_left _ _) hK_geM
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hlogK_ge2 : (2 : ℝ) ≤ Real.log (K : ℝ) :=
    at_log_16_gt_two.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hK16))
  have hlogL : Real.log (L : ℝ) ≤ 2 * Real.log (K : ℝ) := by
    have hL3K : (L : ℝ) ≤ 3 * (K : ℝ) := by exact_mod_cast (show L ≤ 3 * K by omega)
    have hlog3_le2 : Real.log 3 ≤ 2 := by
      simpa [Real.log_exp] using Real.log_le_log (by norm_num : (0 : ℝ) < 3)
        (by linarith [Real.add_one_le_exp (2 : ℝ)] : (3 : ℝ) ≤ Real.exp 2)
    calc Real.log (L : ℝ) ≤ Real.log (3 * (K : ℝ)) :=
          Real.log_le_log (by exact_mod_cast (show 0 < L by omega)) hL3K
      _ = Real.log 3 + Real.log (K : ℝ) := Real.log_mul (by norm_num) (by exact_mod_cast (show K ≠ 0 by omega))
      _ ≤ 2 * Real.log (K : ℝ) := by linarith
  have hll_le : (Nat.log 2 L : ℝ) ≤ 4 * Real.log (K : ℝ) :=
    (at_nat_log_two_le_two_log (by omega)).trans (by linarith)
  have hK_t4 : (1024 : ℝ) / τ ^ 2 ≤ (K : ℝ) ^ (τ / 4) := by
    have hc : (1024 / τ ^ 2 : ℝ) ^ (4 / τ) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right 16 _) hK_geM))
    have hp := Real.rpow_le_rpow (by positivity) hc (by linarith : 0 ≤ τ / 4)
    rwa [← Real.rpow_mul (by positivity),
      show (4 / τ) * (τ / 4) = 1 by field_simp, Real.rpow_one] at hp
  have hsq : (Real.log (K : ℝ)) ^ 2 ≤ (64 / τ ^ 2) * (K : ℝ) ^ (τ / 4) := by
    have h := at_log_sq_le_rpow (by exact_mod_cast (show 1 ≤ K by omega) : (1 : ℝ) ≤ (K : ℝ))
      (by linarith : 0 < τ / 4)
    have heq : (4 : ℝ) / (τ / 4) ^ 2 = 64 / τ ^ 2 := by field_simp; ring
    rwa [heq] at h
  have hsplit : (K : ℝ) ^ (τ / 2) = (K : ℝ) ^ (τ / 4) * (K : ℝ) ^ (τ / 4) := by
    rw [← Real.rpow_add hK_pos]; congr 1; ring
  calc (((Nat.log 2 L) ^ 2 : ℕ) : ℝ)
      = (Nat.log 2 L : ℝ) ^ 2 := by push_cast; rfl
    _ ≤ (4 * Real.log (K : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hll_le 2
    _ = 16 * (Real.log (K : ℝ)) ^ 2 := by ring
    _ ≤ 16 * ((64 / τ ^ 2) * (K : ℝ) ^ (τ / 4)) := by linarith
    _ = (1024 / τ ^ 2) * (K : ℝ) ^ (τ / 4) := by ring
    _ ≤ (K : ℝ) ^ (τ / 4) * (K : ℝ) ^ (τ / 4) :=
        mul_le_mul_of_nonneg_right hK_t4 (Real.rpow_nonneg hK_pos.le _)
    _ = (K : ℝ) ^ (τ / 2) := hsplit.symm

/-- For every `τ > 0`, `C_eff > 0`, and `η > 0`, `PT #302`'s stretched-exponential rate
eventually dominates `C_eff / (log N)^η` (`PT #300`). -/
theorem all_tau_stretched_exp_dominates_polylog_rate {τ C_eff η : ℝ}
    (hτ0 : 0 < τ) (hC : 0 < C_eff) (hη : 0 < η) :
    ∀ᶠ N : ℕ in Filter.atTop,
      3 * (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2)) ≤
        C_eff / (Real.log (N : ℝ)) ^ η := by
  set B : ℝ := max 0 (Real.log (3 / C_eff))
  set M : ℕ := max 16 (Nat.ceil ((max (4 * B) (32 * η / τ) : ℝ) ^ (4 / τ)))
  filter_upwards [Filter.eventually_atTop.mpr ⟨2 ^ (2 * M), fun _ h => h⟩] with N hN
  set L := Nat.log 2 N
  set K := L / 2
  have hL_ge : 2 * M ≤ L := (Nat.le_log_iff_pow_le (by decide : 1 < 2)
    (ne_of_gt (lt_of_lt_of_le (Nat.pow_pos (by decide)) hN))).mpr hN
  have hK_geM : M ≤ K := by omega
  have hK16 : 16 ≤ K := le_trans (le_max_left _ _) hK_geM
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by
    exact lt_of_lt_of_le (Nat.pow_pos (by decide)) hN)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    refine Real.log_pos ?_
    have : 2 ≤ N := le_trans (by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (2 * M) := Nat.pow_le_pow_right (by decide) (by omega)) hN
    exact_mod_cast (show 1 < N by omega)
  have hlogN_le : Real.log (N : ℝ) ≤ 3 * (K : ℝ) := by
    have h1 := Real.log_le_log hN_pos
      (by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le : (N : ℝ) ≤ (2 : ℝ) ^ (L + 1))
    rw [Real.log_pow] at h1
    have hL1 : ((L + 1 : ℕ) : ℝ) ≤ 3 * (K : ℝ) := by exact_mod_cast (show L + 1 ≤ 3 * K by omega)
    nlinarith [at_log_two_bounds.2]
  have hlogK_ge2 : (2 : ℝ) ≤ Real.log (K : ℝ) :=
    at_log_16_gt_two.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hK16))
  have hloglogN : Real.log (Real.log (N : ℝ)) ≤ 2 * Real.log (K : ℝ) := by
    have hlog3_le2 : Real.log 3 ≤ 2 := by
      simpa [Real.log_exp] using Real.log_le_log (by norm_num : (0 : ℝ) < 3)
        (by linarith [Real.add_one_le_exp (2 : ℝ)] : (3 : ℝ) ≤ Real.exp 2)
    calc Real.log (Real.log (N : ℝ)) ≤ Real.log (3 * (K : ℝ)) := Real.log_le_log hlogN_pos hlogN_le
      _ = Real.log 3 + Real.log (K : ℝ) := Real.log_mul (by norm_num) (by exact_mod_cast (show K ≠ 0 by omega))
      _ ≤ 2 * Real.log (K : ℝ) := by linarith
  have hK_t4 : max (4 * B) (32 * η / τ) ≤ (K : ℝ) ^ (τ / 4) := by
    have hnn : 0 ≤ max (4 * B) (32 * η / τ) := le_trans (by positivity) (le_max_right _ _)
    have hc : (max (4 * B) (32 * η / τ)) ^ (4 / τ) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right 16 _) hK_geM))
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hc (by linarith : 0 ≤ τ / 4)
    rwa [← Real.rpow_mul hnn, show (4 / τ) * (τ / 4) = 1 by field_simp, Real.rpow_one] at hp
  have hsplit : (K : ℝ) ^ (τ / 2) = (K : ℝ) ^ (τ / 4) * (K : ℝ) ^ (τ / 4) := by
    rw [← Real.rpow_add hK_pos]; congr 1; ring
  have hlogK_t4 : Real.log (K : ℝ) ≤ (4 / τ) * (K : ℝ) ^ (τ / 4) := by
    have h := at_log_le_rpow_div hK_pos (by linarith : 0 < τ / 4)
    rwa [show (K : ℝ) ^ (τ / 4) / (τ / 4) = (4 / τ) * (K : ℝ) ^ (τ / 4) by field_simp] at h
  have hK_t4_ge1 : (1 : ℝ) ≤ (K : ℝ) ^ (τ / 4) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ K by omega)) (by linarith)
  have hB_bd : B ≤ (1 / 4 : ℝ) * (K : ℝ) ^ (τ / 2) := by
    have h1 : 4 * B ≤ (K : ℝ) ^ (τ / 4) := (le_max_left _ _).trans hK_t4
    rw [hsplit]; nlinarith
  have hη_bd : η * Real.log (Real.log (N : ℝ)) ≤ (1 / 4 : ℝ) * (K : ℝ) ^ (τ / 2) := by
    have h1 : 32 * η / τ ≤ (K : ℝ) ^ (τ / 4) := (le_max_right _ _).trans hK_t4
    rw [hsplit]
    calc η * Real.log (Real.log (N : ℝ))
        ≤ 2 * η * Real.log (K : ℝ) := by linarith [mul_le_mul_of_nonneg_left hloglogN hη.le]
      _ ≤ 2 * η * ((4 / τ) * (K : ℝ) ^ (τ / 4)) := by
          exact mul_le_mul_of_nonneg_left hlogK_t4 (by linarith)
      _ = (1 / 4 : ℝ) * (32 * η / τ) * (K : ℝ) ^ (τ / 4) := by ring
      _ ≤ (1 / 4 : ℝ) * (K : ℝ) ^ (τ / 4) * (K : ℝ) ^ (τ / 4) := by
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 4))
            (Real.rpow_nonneg hK_pos.le (τ / 4))
          linarith
      _ = (1 / 4 : ℝ) * ((K : ℝ) ^ (τ / 4) * (K : ℝ) ^ (τ / 4)) := by ring
  have hmain : Real.log (3 / C_eff) + η * Real.log (Real.log (N : ℝ)) ≤
      (K : ℝ) ^ (τ / 2) * Real.log 2 := by
    have hlog3C : Real.log (3 / C_eff) ≤ B := le_max_right _ _
    have hlog2 := mul_le_mul_of_nonneg_left at_log_two_bounds.1.le (Real.rpow_nonneg hK_pos.le (τ / 2))
    linarith
  have hexp := Real.exp_le_exp.mpr hmain
  rw [Real.exp_add, Real.exp_log (by positivity), mul_comm η _, ← Real.rpow_def_of_pos hlogN_pos] at hexp
  have hrhs : Real.exp ((K : ℝ) ^ (τ / 2) * Real.log 2) = (2 : ℝ) ^ ((K : ℝ) ^ (τ / 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  rw [hrhs] at hexp
  have hmul : 3 * (Real.log (N : ℝ)) ^ η ≤ C_eff * (2 : ℝ) ^ ((K : ℝ) ^ (τ / 2)) := by
    have := mul_le_mul_of_nonneg_left hexp hC.le
    rw [← mul_assoc, mul_div_cancel₀ _ hC.ne'] at this
    exact this
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-! ## 4. Principal Declaration `#302` (`0` Axioms, Zero `PT #298` Dependence) -/

/-- **Principal Declaration `#302` (`0` Axioms, zero dependence on `PT #298`):**
Unconditional stretched-exponential finite-`N` natural-density rate family across every odd
`c ≥ 1` (`3 ∤ c`) and every `τ ∈ (0, 1)`, specialisations at `τ = 1/2` and `τ = 1/4`,
eventual dominance over `PT #237` and `PT #300`, `3x + 5` trap-cycle witnesses `{1, 5, 19, 23}`,
and `collatz_conjecture_closed = false`. -/
theorem odd_c_all_tau_stretched_exp_nat_density_rate_core :
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 → ∀ {τ : ℝ}, 0 < τ → τ < 1 →
      let f : ℕ → ℝ := fun n => Real.exp ((Real.log (n : ℝ)) ^ τ)
      let E := collatzExceptionalSetC c f
      let K₀ := allTauShellThreshold c τ
      16 ≤ K₀ ∧
        (∀ K : ℕ, K₀ ≤ K → dyadicShellDensity E K ≤ (2 : ℝ) ^ (-((K : ℝ) ^ (τ / 2)))) ∧
        HasDyadicShellDecay E ∧
        HasNaturalDensityZero E ∧
        HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMinC c n : ℝ))) ∧
        (∀ N : ℕ, 2 ^ (2 * K₀) ≤ N →
          natDensity E N ≤ 3 * (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2)))) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
      let K₀ := allTauShellThreshold c (1 / 4)
      16 ≤ K₀ ∧
        (∀ N : ℕ, 2 ^ (2 * K₀) ≤ N →
          natDensity (collatzExceptionalSetC c (fun n => Real.exp ((Real.log (n : ℝ)) ^ (1 / 4 : ℝ)))) N ≤
            3 * (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (1 / 8 : ℝ)))) ∧
    (∀ {τ : ℝ}, 0 < τ →
      ∀ᶠ n : ℕ in Filter.atTop,
        Real.exp ((2 ^ 30 : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2) ≤
          Real.exp ((Real.log (n : ℝ)) ^ τ)) ∧
    (∀ {τ : ℝ}, 0 < τ →
      ∀ᶠ N : ℕ in Filter.atTop,
        3 * (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2)) ≤
          3 * (2 : ℝ) ^ (-(((Nat.log 2 (Nat.log 2 N)) ^ 2 : ℕ) : ℝ))) ∧
    (∀ {τ C_eff η : ℝ}, 0 < τ → 0 < C_eff → 0 < η →
      ∀ᶠ N : ℕ in Filter.atTop,
        3 * (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2)) ≤
          C_eff / (Real.log (N : ℝ)) ^ η) ∧
    ((collatzShortcutC 5)^[3] 1 = 1 ∧ (collatzShortcutC 5)^[2] 5 = 5 ∧
      (collatzShortcutC 5)^[5] 19 = 19 ∧ (collatzShortcutC 5)^[5] 23 = 23) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun hc hc3 _ hτ0 hτ1 => unconditional_odd_c_subexp_all_tau_stretched_finite_N_rate hc hc3 hτ0 hτ1,
   fun hc hc3 => unconditional_odd_c_subexp_quarter_stretched_rate hc hc3,
   fun hτ0 => exp_log_pow_tau_dominates_pt237_threshold hτ0,
   fun hτ0 => all_tau_stretched_exp_dominates_pt237 hτ0,
   fun hτ0 hC hη => all_tau_stretched_exp_dominates_polylog_rate hτ0 hC hη,
   by decide,
   ⟨false, rfl⟩⟩

end PostTaoBridge.OddCAllTauStretchedExpNatDensityRateCore

/- APAF Bioinformatics | OddCAllTauStretchedExpNatDensityRateCore.lean | Approved | 2026-12-27 -/
