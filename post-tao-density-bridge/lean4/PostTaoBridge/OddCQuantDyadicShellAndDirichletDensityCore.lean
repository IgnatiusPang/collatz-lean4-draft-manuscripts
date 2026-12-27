/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityBase
import PostTaoBridge.OddCQuantCesaroAndMomentMinimaCore

/-!
# Odd-`c` Dyadic-Interval, Borel-Cantelli Tail, & Dirichlet-Density Core (`PT #305`)

Zero-`PT #298` unconditional analytic number theory results for all odd `c ≥ 1` (`3 ∤ c`),
all `τ ∈ (0, 1)`, and all Dirichlet exponents `σ ∈ [0, 1]` (plus `σ > 1` contrast):
1. Direct two-shell `(N, 2N]` rate (`N ≥ 2^K₀`, `c_sh(τ) > c₁(τ)`).
2. Summable dyadic Borel-Cantelli & harmonic tails (`logWeight ≤ K₀ + 1`, `logDensityAt` tail error).
3. Blowup-free Dirichlet rates (`σ ∈ [0, 1)`) and super-polylog decay `(log N)^A * D_σ → 0`.
4. Certified foils: `3x + 5` trap phase transition, `3x + 3` ideal, and `5x + 1` period-5/7 foil.
5. Principal declaration `#305`: `odd_c_quant_dyadic_shell_and_dirichlet_density_core`
   (`collatz_conjecture_closed = false`).
-/

namespace PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityCore

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCAllTauStretchedExpNatDensityRateCore
open PostTaoBridge.OddCQuantCesaroAndMomentMinimaBase
open PostTaoBridge.OddCQuantCesaroAndMomentMinimaCore
open PostTaoBridge.OddCQuantShortIntervalAndArithProgBase
open PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityBase

/-! ## 1. Explicit Decay Constants & Absorption Helpers -/

noncomputable def c1Rate (τ : ℝ) : ℝ := Real.log 2 * (3 : ℝ) ^ (-(τ / 2))
noncomputable def cShOfTau (τ : ℝ) : ℝ := (Real.log 2) ^ (1 - τ / 2) * (16 / 17 : ℝ) ^ (τ / 2)
noncomputable def cBcShell : ℝ := 3 * Real.log 2 / 4
noncomputable def cBcNat (τ : ℝ) : ℝ := (3 / 4 : ℝ) * c1Rate τ
noncomputable def dirichletShellThreshold (c : ℕ) (τ σ : ℝ) : ℕ :=
  max (allTauShellThreshold c τ) (Nat.ceil ((2 / (1 - σ)) ^ (1 / (1 - τ / 2))))

private lemma log_two_lt_three_quarters : Real.log 2 < (3 / 4 : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 3
  have h2_lt : (2 : ℝ) < Real.exp (3 / 4 : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
  simpa [Real.log_exp] using Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h2_lt

private lemma exp_one_lt_three : Real.exp 1 < (3 : ℝ) := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  have hpos : 0 < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
  rw [Real.exp_neg] at h1
  have h6 : Real.exp (1 / 6 : ℝ) ≤ (6 / 5 : ℝ) := by
    have := mul_le_mul_of_nonneg_right h1 hpos.le; rw [inv_mul_cancel₀ hpos.ne'] at this; linarith
  have hp : (Real.exp (1 / 6 : ℝ)) ^ (6 : ℕ) ≤ (6 / 5 : ℝ) ^ (6 : ℕ) :=
    pow_le_pow_left₀ hpos.le h6 6
  rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith

private lemma two_rpow_split_three_quarters (x : ℝ) :
    (2 : ℝ) ^ (-x) = (2 : ℝ) ^ (-(3 / 4 : ℝ) * x) * (2 : ℝ) ^ (-(1 / 4 : ℝ) * x) := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring

private lemma c1Rate_mul_rpow_le {τ a b : ℝ} (hτ0 : 0 < τ) (ha : 0 ≤ a) (hab : a ≤ 3 * b) :
    c1Rate τ * a ^ (τ / 2) ≤ b ^ (τ / 2) * Real.log 2 := by
  have hr := Real.rpow_le_rpow ha hab (by linarith : 0 ≤ τ / 2)
  rw [Real.mul_rpow (by norm_num) (by linarith)] at hr
  calc c1Rate τ * a ^ (τ / 2)
      ≤ c1Rate τ * ((3 : ℝ) ^ (τ / 2) * b ^ (τ / 2)) :=
        mul_le_mul_of_nonneg_left hr (by unfold c1Rate; positivity)
    _ = Real.log 2 * ((3 : ℝ) ^ (-(τ / 2)) * (3 : ℝ) ^ (τ / 2)) * b ^ (τ / 2) := by
        unfold c1Rate; ring
    _ = b ^ (τ / 2) * Real.log 2 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), neg_add_cancel, Real.rpow_zero, mul_one, mul_comm]

theorem decay_constants_bounds {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (1 / 4 : ℝ) < c1Rate τ ∧ c1Rate τ < 1 ∧
      (1 / 2 : ℝ) < cShOfTau τ ∧ cShOfTau τ < 1 ∧ c1Rate τ < cShOfTau τ := by
  have hl2_lo := real_log_two_ge_half; have hl2_hi := log_two_lt_three_quarters
  have h3_lo : (1 / 2 : ℝ) < (3 : ℝ) ^ (-(τ / 2)) := by
    have hgt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) (by linarith : -(1 / 2 : ℝ) < -(τ / 2))
    have hsq : ((3 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hpos : 0 < (3 : ℝ) ^ (1 / 2 : ℝ) := by positivity
    have hhalf : (1 / 2 : ℝ) < (3 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), one_div]
      exact inv_strictAnti₀ (by positivity) (by nlinarith)
    exact hhalf.trans hgt
  have h3_hi : (3 : ℝ) ^ (-(τ / 2)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hsh_lo : (1 / 2 : ℝ) < cShOfTau τ := by
    have hpow := Real.rpow_lt_rpow (by linarith : 0 ≤ Real.log 2) (by linarith : Real.log 2 < 16 / 17) (by linarith : 0 < τ / 2)
    have hprod : (Real.log 2) ^ (1 - τ / 2) * (Real.log 2) ^ (τ / 2) = Real.log 2 := by
      rw [← Real.rpow_add (by linarith : 0 < Real.log 2)]; simp
    unfold cShOfTau
    linarith [mul_lt_mul_of_pos_left hpow (Real.rpow_pos_of_pos (by linarith : 0 < Real.log 2) (1 - τ / 2))]
  have hsh_hi : cShOfTau τ < 1 := by
    unfold cShOfTau
    have h1 := Real.rpow_lt_one (by linarith : 0 ≤ Real.log 2) (by linarith : Real.log 2 < 1) (by linarith : 0 < 1 - τ / 2)
    have h2 := Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 16 / 17) (by norm_num : (16 / 17 : ℝ) < 1) (by linarith : 0 < τ / 2)
    nlinarith [Real.rpow_pos_of_pos (by linarith : 0 < Real.log 2) (1 - τ / 2)]
  have hc1_lt_sh : c1Rate τ < cShOfTau τ := by
    have hrew : c1Rate τ = (Real.log 2) ^ (1 - τ / 2) * (Real.log 2 / 3) ^ (τ / 2) := by
      unfold c1Rate
      rw [Real.div_rpow (by linarith : 0 ≤ Real.log 2) (by norm_num : (0 : ℝ) ≤ 3),
        show (Real.log 2) ^ (τ / 2) / (3 : ℝ) ^ (τ / 2) = (Real.log 2) ^ (τ / 2) * (3 : ℝ) ^ (-(τ / 2)) by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_eq_mul_inv],
        ← mul_assoc, ← Real.rpow_add (by linarith : 0 < Real.log 2), sub_add_cancel, Real.rpow_one]
    rw [hrew]; unfold cShOfTau
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (by linarith) (by linarith) (by linarith))
      (Real.rpow_pos_of_pos (by linarith : 0 < Real.log 2) (1 - τ / 2))
  exact ⟨by unfold c1Rate; nlinarith, by unfold c1Rate; nlinarith, hsh_lo, hsh_hi, hc1_lt_sh⟩

private lemma two_pow_neg_k_le_exp_cSh {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {N : ℕ} (hk16 : 16 ≤ Nat.log 2 N) :
    (2 : ℝ) ^ (-((Nat.log 2 N : ℕ) : ℝ) ^ (τ / 2)) ≤
      Real.exp (-cShOfTau τ * (Real.log (N : ℝ)) ^ (τ / 2)) := by
  set k := Nat.log 2 N
  have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h0 => by simp [k, h0] at hk16
  have hl2_pos : 0 < Real.log 2 := by linarith [real_log_two_ge_half]
  have hlogN : Real.log (N : ℝ) ≤ ((17 / 16 : ℝ) * (k : ℝ)) * Real.log 2 := by
    have h1 := Real.log_le_log (by exact_mod_cast hN_pos)
      (by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le : (N : ℝ) ≤ (2 : ℝ) ^ (k + 1))
    rw [Real.log_pow] at h1
    have : ((k + 1 : ℕ) : ℝ) ≤ (17 / 16 : ℝ) * (k : ℝ) := by
      have : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk16
      push_cast; linarith
    nlinarith
  have hr := Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast hN_pos)) hlogN (by linarith : 0 ≤ τ / 2)
  rw [Real.mul_rpow (by positivity) hl2_pos.le, Real.mul_rpow (by norm_num) (Nat.cast_nonneg k)] at hr
  have hprod : cShOfTau τ * (Real.log (N : ℝ)) ^ (τ / 2) ≤ (k : ℝ) ^ (τ / 2) * Real.log 2 :=
    (mul_le_mul_of_nonneg_left hr (by unfold cShOfTau; positivity)).trans_eq (by
      calc cShOfTau τ * (((17 / 16 : ℝ) ^ (τ / 2) * (k : ℝ) ^ (τ / 2)) * (Real.log 2) ^ (τ / 2))
          = ((16 / 17 : ℝ) ^ (τ / 2) * (17 / 16 : ℝ) ^ (τ / 2)) *
              ((Real.log 2) ^ (1 - τ / 2) * (Real.log 2) ^ (τ / 2)) * (k : ℝ) ^ (τ / 2) := by unfold cShOfTau; ring
        _ = (k : ℝ) ^ (τ / 2) * Real.log 2 := by
            rw [← Real.mul_rpow (by norm_num) (by norm_num),
              show (16 / 17 : ℝ) * (17 / 16 : ℝ) = 1 by norm_num, Real.one_rpow, one_mul,
              ← Real.rpow_add hl2_pos, sub_add_cancel, Real.rpow_one, mul_comm])
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma two_pow_neg_half_L_le_exp_c1 {τ : ℝ} (hτ0 : 0 < τ) (_hτ1 : τ < 1)
    {N : ℕ} (hL32 : 32 ≤ Nat.log 2 N) :
    (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2)) ≤
      Real.exp (-c1Rate τ * (Real.log (N : ℝ)) ^ (τ / 2)) := by
  set L := Nat.log 2 N
  have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h0 => by simp [L, h0] at hL32
  have hlogN : Real.log (N : ℝ) ≤ 3 * ((L / 2 : ℕ) : ℝ) := by
    have h1 := Real.log_le_log (by exact_mod_cast hN_pos)
      (by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le : (N : ℝ) ≤ (2 : ℝ) ^ (L + 1))
    rw [Real.log_pow] at h1
    have : ((L + 1 : ℕ) : ℝ) ≤ 3 * ((L / 2 : ℕ) : ℝ) := by exact_mod_cast (show L + 1 ≤ 3 * (L / 2) by omega)
    nlinarith [real_log_two_lt_one]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact Real.exp_le_exp.mpr (by linarith [c1Rate_mul_rpow_le hτ0 (Real.log_nonneg (by exact_mod_cast hN_pos)) hlogN])

private lemma stretched_quarter_le_inv_sq {c K : ℕ} {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hK : allTauShellThreshold c τ ≤ K) :
    (2 : ℝ) ^ (-(1 / 4 : ℝ) * (K : ℝ) ^ (τ / 2)) ≤ 1 / (K : ℝ) ^ 2 := by
  have hK16 : 16 ≤ K := le_trans (allTauShellThreshold_ge_16 c τ) hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hK_pref : (12416 : ℝ) / τ ^ 2 ≤ (K : ℝ) ^ (τ / 4) := by
    have hc : (12416 / τ ^ 2 : ℝ) ^ (4 / τ) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hK))))
    have hp := Real.rpow_le_rpow (by positivity) hc (by linarith : 0 ≤ τ / 4)
    rwa [← Real.rpow_mul (by positivity), show (4 / τ) * (τ / 4) = 1 by field_simp, Real.rpow_one] at hp
  have hlogK : 16 * Real.log (K : ℝ) ≤ (64 / τ) * (K : ℝ) ^ (τ / 4) := by
    have h1 : Real.log ((K : ℝ) ^ (τ / 4)) ≤ (K : ℝ) ^ (τ / 4) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hK_pos _)
    rw [Real.log_rpow hK_pos] at h1
    have h2 : Real.log (K : ℝ) ≤ (4 / τ) * (K : ℝ) ^ (τ / 4) := by
      rw [show (4 / τ) * (K : ℝ) ^ (τ / 4) = (K : ℝ) ^ (τ / 4) / (τ / 4) by field_simp,
        le_div_iff₀ (by linarith : 0 < τ / 4)]; linarith
    have h16 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 16)
    have hrew : 16 * ((4 / τ) * (K : ℝ) ^ (τ / 4)) = (64 / τ) * (K : ℝ) ^ (τ / 4) := by ring
    linarith
  have h64 : (64 : ℝ) / τ ≤ (12416 : ℝ) / τ ^ 2 := by rw [div_le_div_iff₀ hτ0 (by positivity)]; nlinarith
  have hsplit : (K : ℝ) ^ (τ / 2) = (K : ℝ) ^ (τ / 4) * (K : ℝ) ^ (τ / 4) := by
    rw [← Real.rpow_add hK_pos]; congr 1; ring
  have h16log : 16 * Real.log (K : ℝ) ≤ (K : ℝ) ^ (τ / 2) := by
    rw [hsplit]; exact hlogK.trans (mul_le_mul_of_nonneg_right (h64.trans hK_pref) (by positivity))
  have hl2 := mul_le_mul_of_nonneg_left real_log_two_ge_half.le
    (show 0 ≤ (1 / 4 : ℝ) * (K : ℝ) ^ (τ / 2) by positivity)
  have hsq_le : (K : ℝ) ^ 2 ≤ (2 : ℝ) ^ ((1 / 4 : ℝ) * (K : ℝ) ^ (τ / 2)) := by
    have hpow2 : (K : ℝ) ^ 2 = Real.exp (2 * Real.log (K : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hK_pos]; congr 1; ring
    have hpowR : Real.exp ((1 / 4 : ℝ) * (K : ℝ) ^ (τ / 2) * Real.log 2) =
        (2 : ℝ) ^ ((1 / 4 : ℝ) * (K : ℝ) ^ (τ / 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    exact hpow2.le.trans ((Real.exp_le_exp.mpr (by linarith)).trans_eq hpowR)
  have hrew : (2 : ℝ) ^ (-(1 / 4 : ℝ) * (K : ℝ) ^ (τ / 2)) =
      ((2 : ℝ) ^ ((1 / 4 : ℝ) * (K : ℝ) ^ (τ / 2)))⁻¹ := by
    rw [show -(1 / 4 : ℝ) * (K : ℝ) ^ (τ / 2) = -((1 / 4 : ℝ) * (K : ℝ) ^ (τ / 2)) by ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hrew]; simpa only [one_div] using inv_anti₀ (by positivity : (0 : ℝ) < (K : ℝ) ^ 2) hsq_le

/-! ## 2. Family 1: Direct Two-Shell Dyadic-Interval `(N, 2N]` Rate -/

theorem unconditional_odd_c_dyadic_interval_rate
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    let E := collatzExceptionalSetC c (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))
    let K₀ := allTauShellThreshold c τ
    (∀ N : ℕ, 2 ^ K₀ ≤ N →
      dyadicIntervalDensity E N ≤ 3 * (2 : ℝ) ^ (-((Nat.log 2 N : ℕ) : ℝ) ^ (τ / 2)) ∧
        dyadicIntervalDensity E N ≤ 3 * Real.exp (-cShOfTau τ * (Real.log (N : ℝ)) ^ (τ / 2))) ∧
    (∀ N : ℕ, 2 ^ (2 * K₀) ≤ N →
      dyadicIntervalDensity E N ≤ 6 * Real.exp (-c1Rate τ * (Real.log (N : ℝ)) ^ (τ / 2))) := by
  intro E K₀
  have hK0_16 := allTauShellThreshold_ge_16 c τ
  have h302 := unconditional_odd_c_subexp_all_tau_stretched_finite_N_rate hc hc3 hτ0 hτ1
  refine ⟨fun N hN => ?_, fun N hN => ?_⟩
  · have hN_pos : 0 < N := lt_of_lt_of_le (Nat.pow_pos (by decide)) hN
    have hk_ge : K₀ ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hN_pos.ne').mpr hN
    have hk1 := (h302.2.1 (Nat.log 2 N + 1) (by omega)).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ (Nat.log 2 N)) (by linarith))))
    have hdi := dyadicIntervalDensity_le_two_shell_bound E hN_pos (by positivity)
      (h302.2.1 (Nat.log 2 N) hk_ge) hk1
    exact ⟨hdi, hdi.trans (mul_le_mul_of_nonneg_left
      (two_pow_neg_k_le_exp_cSh hτ0 hτ1 (le_trans hK0_16 hk_ge)) (by norm_num))⟩
  · have hN_pos : 0 < N := lt_of_lt_of_le (Nat.pow_pos (by decide)) hN
    have hL32 : 32 ≤ Nat.log 2 N := by
      have := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hN_pos.ne').mpr hN; omega
    have htr := (shortIntDensity_le_natDensity_transfer E hN_pos).2 le_rfl
    have hfac : 2 * (N : ℝ) / (N : ℝ) = 2 := by
      have : (N : ℝ) ≠ 0 := by exact_mod_cast hN_pos.ne'
      field_simp
    have hnd := h302.2.2.2.2.2 (2 * N) (le_trans hN (by omega))
    have hlog2N : Nat.log 2 (2 * N) = Nat.log 2 N + 1 := by
      rw [mul_comm]; exact Nat.log_mul_base (by decide) hN_pos.ne'
    have hmono : (2 : ℝ) ^ (-((Nat.log 2 (2 * N) / 2 : ℕ) : ℝ) ^ (τ / 2)) ≤
        (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast (by rw [hlog2N]; omega : Nat.log 2 N / 2 ≤ Nat.log 2 (2 * N) / 2)) (by linarith)))
    have hdi : dyadicIntervalDensity E N ≤ 2 * natDensity E (2 * N) := by
      unfold dyadicIntervalDensity; rw [hfac, ← Nat.two_mul] at htr; exact htr
    linarith [two_pow_neg_half_L_le_exp_c1 hτ0 hτ1 hL32,
      mul_le_mul_of_nonneg_left (hnd.trans (mul_le_mul_of_nonneg_left hmono (by norm_num))) (by norm_num : (0 : ℝ) ≤ 2)]

/-! ## 3. Family 2: Summable Dyadic Borel-Cantelli & Harmonic Tails -/

theorem unconditional_odd_c_borel_cantelli_tails
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    let E := collatzExceptionalSetC c (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))
    let K₀ := allTauShellThreshold c τ
    Summable (dyadicShellDensity E) ∧
    Summable (fun k : ℕ => ∑ n ∈ dyadicShell E k, (1 : ℝ) / (n : ℝ)) ∧
    Summable (fun k : ℕ => natDensity E (2 ^ k)) ∧
    (∀ K : ℕ, K₀ ≤ K →
      (∑' j : ℕ, dyadicShellDensity E (K + j)) ≤ (2 / (K : ℝ)) * Real.exp (-cBcShell * (K : ℝ) ^ (τ / 2)) ∧
        (∑' j : ℕ, dyadicShellDensity E (K + j)) ≤ Real.exp (-cBcShell * (K : ℝ) ^ (τ / 2)) ∧
        logWeightTail E K ≤ (2 / (K : ℝ)) * Real.exp (-cBcShell * (K : ℝ) ^ (τ / 2))) ∧
    (∀ K : ℕ, 2 * K₀ ≤ K →
      (∑' j : ℕ, natDensity E (2 ^ (K + j))) ≤ (12 / ((K / 2 : ℕ) : ℝ)) * Real.exp (-cBcNat τ * (K : ℝ) ^ (τ / 2)) ∧
        (∑' j : ℕ, natDensity E (2 ^ (K + j))) ≤ Real.exp (-cBcNat τ * (K : ℝ) ^ (τ / 2))) ∧
    (∀ N : ℕ, logWeight E N ≤ ((K₀ + 1 : ℕ) : ℝ)) ∧
    (∀ K N : ℕ, K₀ ≤ K → 2 ^ K ≤ N →
      0 ≤ logDensityAt E N - logWeight E (2 ^ K - 1) / logNorm N ∧
        logDensityAt E N - logWeight E (2 ^ K - 1) / logNorm N ≤
          (4 / ((K : ℝ) * (Nat.log 2 N : ℝ))) * Real.exp (-cBcShell * (K : ℝ) ^ (τ / 2))) := by
  intro E K₀
  have hK0_16 := allTauShellThreshold_ge_16 c τ
  have h302 := unconditional_odd_c_subexp_all_tau_stretched_finite_N_rate hc hc3 hτ0 hτ1
  have hsh_sum_range : ∀ K m : ℕ, K₀ ≤ K →
      ∑ j ∈ Finset.range m, dyadicShellDensity E (K + j) ≤
        (2 / (K : ℝ)) * Real.exp (-cBcShell * (K : ℝ) ^ (τ / 2)) := fun K m hK => by
    have hpt : ∀ j : ℕ, dyadicShellDensity E (K + j) ≤
        Real.exp (-cBcShell * (K : ℝ) ^ (τ / 2)) * (1 / ((K + j : ℕ) : ℝ) ^ 2) := fun j => by
      have hp1 : (2 : ℝ) ^ (-(3 / 4 : ℝ) * ((K + j : ℕ) : ℝ) ^ (τ / 2)) ≤
          Real.exp (-cBcShell * (K : ℝ) ^ (τ / 2)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hm := Real.rpow_le_rpow (Nat.cast_nonneg _)
          (by exact_mod_cast Nat.le_add_right K j : (K : ℝ) ≤ ((K + j : ℕ) : ℝ)) (by linarith : 0 ≤ τ / 2)
        have hrew : -(3 / 4 : ℝ) * ((K + j : ℕ) : ℝ) ^ (τ / 2) * Real.log 2 =
            -(3 * Real.log 2 / 4) * ((K + j : ℕ) : ℝ) ^ (τ / 2) := by ring
        rw [mul_comm (Real.log 2), hrew]; unfold cBcShell
        exact Real.exp_le_exp.mpr (by nlinarith [real_log_two_ge_half])
      have hp2 := stretched_quarter_le_inv_sq (c := c) hτ0 hτ1 (by omega : K₀ ≤ K + j)
      exact (h302.2.1 (K + j) (by omega)).trans
        ((two_rpow_split_three_quarters _).le.trans (mul_le_mul hp1 hp2 (by positivity) (by positivity)))
    calc ∑ j ∈ Finset.range m, dyadicShellDensity E (K + j)
        ≤ Real.exp (-cBcShell * (K : ℝ) ^ (τ / 2)) *
            ∑ j ∈ Finset.range m, (1 : ℝ) / ((K + j : ℕ) : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hpt j
      _ ≤ Real.exp (-cBcShell * (K : ℝ) ^ (τ / 2)) * (2 / (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le_two_div (by omega)) (by positivity)
      _ = (2 / (K : ℝ)) * Real.exp (-cBcShell * (K : ℝ) ^ (τ / 2)) := mul_comm _ _
  have hsh_shift : ∀ K : ℕ, K₀ ≤ K → Summable (fun j : ℕ => dyadicShellDensity E (K + j)) :=
    fun K hK => summable_of_sum_range_le (fun _ => by unfold dyadicShellDensity; positivity) (fun m => hsh_sum_range K m hK)
  have hsh_summ : Summable (dyadicShellDensity E) :=
    (summable_nat_add_iff K₀).mp (by simpa [add_comm] using hsh_shift K₀ le_rfl)
  have hwt_summ : Summable (fun k : ℕ => ∑ n ∈ dyadicShell E k, (1 : ℝ) / (n : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => by positivity)
      (fun k => (dyadic_shell_logWeight_bounds E k 1).1.2) hsh_summ
  have hnat_sum_range : ∀ K m : ℕ, 2 * K₀ ≤ K →
      ∑ j ∈ Finset.range m, natDensity E (2 ^ (K + j)) ≤
        (12 / ((K / 2 : ℕ) : ℝ)) * Real.exp (-cBcNat τ * (K : ℝ) ^ (τ / 2)) := fun K m hK => by
    have hpt : ∀ j : ℕ, natDensity E (2 ^ (K + j)) ≤
        3 * Real.exp (-cBcNat τ * (K : ℝ) ^ (τ / 2)) * (1 / (((K + j) / 2 : ℕ) : ℝ) ^ 2) := fun j => by
      have hnd := h302.2.2.2.2.2 (2 ^ (K + j)) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.log_pow (by decide : 1 < 2)] at hnd
      set q := (K + j) / 2
      have hp1 : (2 : ℝ) ^ (-(3 / 4 : ℝ) * (q : ℝ) ^ (τ / 2)) ≤ Real.exp (-cBcNat τ * (K : ℝ) ^ (τ / 2)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hc1 := c1Rate_mul_rpow_le hτ0 (Nat.cast_nonneg K)
          (by exact_mod_cast (show K ≤ 3 * q by omega) : (K : ℝ) ≤ 3 * (q : ℝ))
        exact Real.exp_le_exp.mpr (by unfold cBcNat; linarith)
      have hp2 := stretched_quarter_le_inv_sq (c := c) hτ0 hτ1 (by omega : K₀ ≤ q)
      have hmul := mul_le_mul_of_nonneg_left
        ((two_rpow_split_three_quarters _).le.trans (mul_le_mul hp1 hp2 (by positivity) (by positivity)))
        (by norm_num : (0 : ℝ) ≤ 3)
      calc natDensity E (2 ^ (K + j))
          ≤ 3 * (2 : ℝ) ^ (-((q : ℝ) ^ (τ / 2))) := hnd
        _ ≤ 3 * (Real.exp (-cBcNat τ * (K : ℝ) ^ (τ / 2)) * (1 / (q : ℝ) ^ 2)) := hmul
        _ = 3 * Real.exp (-cBcNat τ * (K : ℝ) ^ (τ / 2)) * (1 / (q : ℝ) ^ 2) := by ring
    have hpair : ∀ t : ℕ, ∑ j ∈ Finset.range (2 * t), (1 : ℝ) / (((K + j) / 2 : ℕ) : ℝ) ^ 2 ≤
        2 * ∑ i ∈ Finset.range t, (1 : ℝ) / ((K / 2 + i : ℕ) : ℝ) ^ 2 := fun t => by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [show 2 * (t + 1) = 2 * t + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        have hstep : ∀ d : ℕ, (1 : ℝ) / (((K + (2 * t + d)) / 2 : ℕ) : ℝ) ^ 2 ≤
            1 / ((K / 2 + t : ℕ) : ℝ) ^ 2 := fun d =>
          one_div_le_one_div_of_le (pow_pos (Nat.cast_pos.mpr (by omega)) 2)
            (by exact_mod_cast (Nat.pow_le_pow_left (show K / 2 + t ≤ (K + (2 * t + d)) / 2 by omega) 2))
        linarith [show (1 : ℝ) / (((K + 2 * t) / 2 : ℕ) : ℝ) ^ 2 ≤ 1 / ((K / 2 + t : ℕ) : ℝ) ^ 2 by simpa using hstep 0, hstep 1]
    have hinv : ∑ j ∈ Finset.range (2 * m), (1 : ℝ) / (((K + j) / 2 : ℕ) : ℝ) ^ 2 ≤ 4 / ((K / 2 : ℕ) : ℝ) :=
      (hpair m).trans (by
        have h := mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le_two_div (K := K / 2) (m := m) (by omega)) (by norm_num : (0 : ℝ) ≤ 2)
        have hrew : 2 * (2 / ((K / 2 : ℕ) : ℝ)) = 4 / ((K / 2 : ℕ) : ℝ) := by ring
        linarith)
    calc ∑ j ∈ Finset.range m, natDensity E (2 ^ (K + j))
        ≤ ∑ j ∈ Finset.range (2 * m), natDensity E (2 ^ (K + j)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by unfold natDensity; positivity)
      _ ≤ 3 * Real.exp (-cBcNat τ * (K : ℝ) ^ (τ / 2)) *
            ∑ j ∈ Finset.range (2 * m), (1 : ℝ) / (((K + j) / 2 : ℕ) : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hpt j
      _ ≤ 3 * Real.exp (-cBcNat τ * (K : ℝ) ^ (τ / 2)) * (4 / ((K / 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (12 / ((K / 2 : ℕ) : ℝ)) * Real.exp (-cBcNat τ * (K : ℝ) ^ (τ / 2)) := by ring
  have hnat_summ : Summable (fun k : ℕ => natDensity E (2 ^ k)) :=
    (summable_nat_add_iff (2 * K₀)).mp (by
      simpa [add_comm] using summable_of_sum_range_le (fun _ => by unfold natDensity; positivity)
        (fun m => hnat_sum_range (2 * K₀) m le_rfl))
  have hlogW_all : ∀ N : ℕ, logWeight E N ≤ ((K₀ + 1 : ℕ) : ℝ) := fun N => by
    set M := max K₀ (Nat.log 2 N + 1)
    have hN_le : N ≤ 2 ^ M - 1 := Nat.le_sub_one_of_lt (lt_of_lt_of_le
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right K₀ (Nat.log 2 N + 1))))
    have hsd : logWeight E N ≤ ∑ k ∈ Finset.range M, dyadicShellDensity E k :=
      (logWeight_mono_le E hN_le).trans ((logWeight_two_pow_sub_one_eq_shells E M).le.trans
        (Finset.sum_le_sum fun k _ => (dyadic_shell_logWeight_bounds E k 1).1.2))
    rw [show M = K₀ + (M - K₀) by have := le_max_left K₀ (Nat.log 2 N + 1); omega, Finset.sum_range_add] at hsd
    have hhead : ∑ k ∈ Finset.range K₀, dyadicShellDensity E k ≤ (K₀ : ℝ) :=
      (Finset.sum_le_sum fun k _ => cm_shell_card_le_pow E k).trans_eq (by simp)
    have htail : ∑ j ∈ Finset.range (M - K₀), dyadicShellDensity E (K₀ + j) ≤ 1 := by
      have h2 : (2 / (K₀ : ℝ)) ≤ 1 := (div_le_one (by exact_mod_cast (show 0 < K₀ by omega))).mpr (by exact_mod_cast (show 2 ≤ K₀ by omega))
      have h3 : Real.exp (-cBcShell * (K₀ : ℝ) ^ (τ / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by unfold cBcShell; nlinarith [real_log_two_ge_half, Real.rpow_nonneg (Nat.cast_nonneg K₀) (τ / 2)])
      exact (hsh_sum_range K₀ (M - K₀) le_rfl).trans (by nlinarith [Real.exp_pos (-cBcShell * (K₀ : ℝ) ^ (τ / 2))])
    push_cast; linarith
  refine ⟨hsh_summ, hwt_summ, hnat_summ, fun K hK => ?_, fun K hK => ?_, hlogW_all, fun K N hK hN => ?_⟩
  · have hts : (∑' j : ℕ, dyadicShellDensity E (K + j)) ≤ (2 / (K : ℝ)) * Real.exp (-cBcShell * (K : ℝ) ^ (τ / 2)) :=
      Real.tsum_le_of_sum_range_le (fun _ => by unfold dyadicShellDensity; positivity) (fun m => hsh_sum_range K m hK)
    have h2K : (2 / (K : ℝ)) ≤ 1 := (div_le_one (by exact_mod_cast (show 0 < K by omega))).mpr (by exact_mod_cast (show 2 ≤ K by omega))
    have hlog_ts : logWeightTail E K ≤ ∑' j : ℕ, dyadicShellDensity E (K + j) :=
      Summable.tsum_le_tsum (fun j => (dyadic_shell_logWeight_bounds E (K + j) 1).1.2)
        (hwt_summ.comp_injective (add_right_injective K)) (hsh_shift K hK)
    exact ⟨hts, hts.trans (mul_le_of_le_one_left (by positivity) h2K), hlog_ts.trans hts⟩
  · have hts : (∑' j : ℕ, natDensity E (2 ^ (K + j))) ≤ (12 / ((K / 2 : ℕ) : ℝ)) * Real.exp (-cBcNat τ * (K : ℝ) ^ (τ / 2)) :=
      Real.tsum_le_of_sum_range_le (fun _ => by unfold natDensity; positivity) (fun m => hnat_sum_range K m hK)
    have h12 : (12 / ((K / 2 : ℕ) : ℝ)) ≤ 1 :=
      (div_le_one (by exact_mod_cast (show 0 < K / 2 by omega))).mpr (by exact_mod_cast (show 12 ≤ K / 2 by omega))
    exact ⟨hts, hts.trans (mul_le_of_le_one_left (by positivity) h12)⟩
  · set L := Nat.log 2 N
    have hN_pos : 0 < N := lt_of_lt_of_le (Nat.pow_pos (by decide)) hN
    have hKL : K ≤ L := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hN_pos.ne').mpr hN
    have hnorm_lb : (L : ℝ) / 2 ≤ logNorm N :=
      ((dyadic_shell_logWeight_bounds E 0 L).2.1 (by omega)).trans
        (logNorm_mono_le (le_trans (Nat.sub_le _ 1) (Nat.pow_log_le_self 2 hN_pos.ne')))
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hdiff_nn : 0 ≤ logWeight E N - logWeight E (2 ^ K - 1) :=
      sub_nonneg.mpr (logWeight_mono_le E (le_trans (Nat.sub_le _ 1) hN))
    have hdiff_ub : logWeight E N - logWeight E (2 ^ K - 1) ≤
        (2 / (K : ℝ)) * Real.exp (-cBcShell * (K : ℝ) ^ (τ / 2)) := by
      have h1 := sub_le_sub_right (logWeight_mono_le E
        (Nat.le_sub_one_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N))) (logWeight E (2 ^ K - 1))
      rw [logWeight_two_pow_sub_one_eq_shells E (L + 1), logWeight_two_pow_sub_one_eq_shells E K,
        show L + 1 = K + (L + 1 - K) by omega, Finset.sum_range_add, add_sub_cancel_left] at h1
      rw [logWeight_two_pow_sub_one_eq_shells E K]
      exact h1.trans ((Finset.sum_le_sum fun j _ => (dyadic_shell_logWeight_bounds E (K + j) 1).1.2).trans
        (hsh_sum_range K (L + 1 - K) hK))
    have heq : logDensityAt E N - logWeight E (2 ^ K - 1) / logNorm N =
        (logWeight E N - logWeight E (2 ^ K - 1)) / logNorm N := by unfold logDensityAt; rw [sub_div]
    rw [heq]
    refine ⟨div_nonneg hdiff_nn (by linarith),
      (div_le_div₀ (by positivity) hdiff_ub (by linarith) hnorm_lb).trans_eq ?_⟩
    have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
    field_simp [hK_ne, hL_pos.ne']; ring

/-! ## 4. Family 3: Uniform Dirichlet Density Rates (`σ ∈ [0, 1)`) -/

theorem unconditional_odd_c_dirichlet_density_rate
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) {τ σ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    let E := collatzExceptionalSetC c (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))
    let K₀ := allTauShellThreshold c τ
    let Kσ := dirichletShellThreshold c τ σ
    let Cσ := max (6 : ℝ) (Real.exp (c1Rate τ * (Real.log ((2 ^ (2 * Kσ) : ℕ) : ℝ)) ^ (τ / 2)))
    (∀ N : ℕ, 2 ^ (2 * K₀) ≤ N → dirichletDensityAt E σ N ≤
        2 * (N : ℝ) ^ (-((1 - σ) / 3)) + 4 * Real.exp (-c1Rate τ * (Real.log (N : ℝ)) ^ (τ / 2))) ∧
    (∀ N : ℕ, 2 ^ (2 * Kσ) ≤ N → dirichletDensityAt E σ N ≤ 6 * Real.exp (-c1Rate τ * (Real.log (N : ℝ)) ^ (τ / 2))) ∧
    (∀ N : ℕ, 1 ≤ N → dirichletDensityAt E σ N ≤ Cσ * Real.exp (-c1Rate τ * (Real.log (N : ℝ)) ^ (τ / 2))) ∧
    Filter.Tendsto (dirichletDensityAt E σ) Filter.atTop (nhds 0) ∧
    (∀ A : ℝ, Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ A * dirichletDensityAt E σ N)
      Filter.atTop (nhds 0)) := by
  dsimp only
  set E := collatzExceptionalSetC c (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))
  set K₀ := allTauShellThreshold c τ
  set Kσ := dirichletShellThreshold c τ σ
  set Cσ := max (6 : ℝ) (Real.exp (c1Rate τ * (Real.log ((2 ^ (2 * Kσ) : ℕ) : ℝ)) ^ (τ / 2)))
  have hK0_16 := allTauShellThreshold_ge_16 c τ
  have hKσ_ge : K₀ ≤ Kσ := le_max_left _ _
  have hshell := (unconditional_odd_c_subexp_all_tau_stretched_finite_N_rate hc hc3 hτ0 hτ1).2.1
  have htwo_base : ∀ N : ℕ, 2 ^ (2 * K₀) ≤ N → dirichletDensityAt E σ N ≤
      2 * (2 : ℝ) ^ (-(1 - σ) * ((Nat.log 2 N - Nat.log 2 N / 2 : ℕ) : ℝ)) +
        4 * (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2)) := fun N hN => by
    have hN_pos : 0 < N := lt_of_lt_of_le (Nat.pow_pos (by decide)) hN
    have hL_ge : 2 * K₀ ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hN_pos.ne').mpr hN
    have hN2 : 2 ≤ N := le_trans (by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (2 * K₀) := Nat.pow_le_pow_right (by decide) (by omega)) hN
    exact dirichletDensityAt_two_piece_transfer E hσ0 hσ1 hN2 (Nat.div_le_self _ 2) (by positivity)
      (fun k hk _ => (hshell k (by omega)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (neg_le_neg (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hk) (by linarith)))))
  have htwo_term : ∀ N : ℕ, 2 ^ (2 * K₀) ≤ N → dirichletDensityAt E σ N ≤
      2 * (N : ℝ) ^ (-((1 - σ) / 3)) + 4 * Real.exp (-c1Rate τ * (Real.log (N : ℝ)) ^ (τ / 2)) := fun N hN => by
    set L := Nat.log 2 N
    have hN_pos : 0 < N := lt_of_lt_of_le (Nat.pow_pos (by decide)) hN
    have hL32 : 32 ≤ L := by have := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hN_pos.ne').mpr hN; omega
    have h1 : (2 : ℝ) ^ (-(1 - σ) * ((L - L / 2 : ℕ) : ℝ)) ≤ (N : ℝ) ^ (-((1 - σ) / 3)) := by
      have hlogN : Real.log (N : ℝ) ≤ 3 * ((L - L / 2 : ℕ) : ℝ) * Real.log 2 := by
        have h := Real.log_le_log (by exact_mod_cast hN_pos)
          (by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le : (N : ℝ) ≤ (2 : ℝ) ^ (L + 1))
        rw [Real.log_pow] at h
        have : ((L + 1 : ℕ) : ℝ) ≤ 3 * ((L - L / 2 : ℕ) : ℝ) := by exact_mod_cast (show L + 1 ≤ 3 * (L - L / 2) by omega)
        nlinarith [real_log_two_ge_half]
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos (by exact_mod_cast hN_pos : (0 : ℝ) < (N : ℝ))]
      exact Real.exp_le_exp.mpr (by nlinarith)
    linarith [htwo_base N hN, two_pow_neg_half_L_le_exp_c1 hτ0 hτ1 hL32]
  have hpure_pow : ∀ N : ℕ, 2 ^ (2 * Kσ) ≤ N →
      dirichletDensityAt E σ N ≤ 6 * (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2)) := fun N hN => by
    set L := Nat.log 2 N; set M := L / 2
    have hN_pos : 0 < N := lt_of_lt_of_le (Nat.pow_pos (by decide)) hN
    have hM_ge : Kσ ≤ M := by have := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hN_pos.ne').mpr hN; omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have h1s : 0 < 1 - σ := by linarith
    have h1t : 0 < 1 - τ / 2 := by linarith
    have hceil : (2 / (1 - σ)) ≤ (M : ℝ) ^ (1 - τ / 2) := by
      have h0 : (2 / (1 - σ)) ^ (1 / (1 - τ / 2)) ≤ (M : ℝ) :=
        (Nat.le_ceil ((2 / (1 - σ)) ^ (1 / (1 - τ / 2)))).trans
          (by exact_mod_cast (le_trans (le_max_right _ _) hM_ge))
      have hp := Real.rpow_le_rpow (by positivity) h0 h1t.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h1t.ne', Real.rpow_one] at hp
    have hM_dom : (M : ℝ) ^ (τ / 2) ≤ (1 - σ) * (M : ℝ) := by
      have hsplit : (M : ℝ) ^ (τ / 2) * (M : ℝ) ^ (1 - τ / 2) = (M : ℝ) := by
        rw [← Real.rpow_add hM_pos]; simp
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hceil (Real.rpow_nonneg hM_pos.le (τ / 2))) h1s.le
      rw [hsplit, show (1 - σ) * ((M : ℝ) ^ (τ / 2) * (2 / (1 - σ))) = 2 * (M : ℝ) ^ (τ / 2) by field_simp] at hm
      linarith [Real.rpow_nonneg hM_pos.le (τ / 2)]
    have hpow_cmp : (2 : ℝ) ^ (-(1 - σ) * ((L - M : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-((M : ℝ) ^ (τ / 2))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (M : ℝ) ≤ ((L - M : ℕ) : ℝ) := by exact_mod_cast (show M ≤ L - M by omega)
        nlinarith)
    linarith [htwo_base N (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hN)]
  have hpure : ∀ N : ℕ, 2 ^ (2 * Kσ) ≤ N →
      dirichletDensityAt E σ N ≤ 6 * Real.exp (-c1Rate τ * (Real.log (N : ℝ)) ^ (τ / 2)) := fun N hN => by
    have hN_pos : 0 < N := lt_of_lt_of_le (Nat.pow_pos (by decide)) hN
    have hL32 : 32 ≤ Nat.log 2 N := by have := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hN_pos.ne').mpr hN; omega
    exact (hpure_pow N hN).trans (mul_le_mul_of_nonneg_left (two_pow_neg_half_L_le_exp_c1 hτ0 hτ1 hL32) (by norm_num))
  have hall_N : ∀ N : ℕ, 1 ≤ N →
      dirichletDensityAt E σ N ≤ Cσ * Real.exp (-c1Rate τ * (Real.log (N : ℝ)) ^ (τ / 2)) := fun N hN => by
    by_cases hbig : 2 ^ (2 * Kσ) ≤ N
    · exact (hpure N hbig).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hlog_mono := Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ (N : ℝ)))
        (Real.log_le_log (by exact_mod_cast hN : (0 : ℝ) < (N : ℝ))
          (by exact_mod_cast (show N ≤ 2 ^ (2 * Kσ) by omega) : (N : ℝ) ≤ ((2 ^ (2 * Kσ) : ℕ) : ℝ)))
        (by linarith : 0 ≤ τ / 2)
      have hc1_pos : 0 < c1Rate τ := by linarith [(decay_constants_bounds hτ0 hτ1).1]
      exact (dirichletDensityAt_bounds E σ N).2.trans (calc
        (1 : ℝ) = Real.exp (c1Rate τ * (Real.log ((2 ^ (2 * Kσ) : ℕ) : ℝ)) ^ (τ / 2)) *
            Real.exp (-c1Rate τ * (Real.log ((2 ^ (2 * Kσ) : ℕ) : ℝ)) ^ (τ / 2)) := by rw [← Real.exp_add]; simp
        _ ≤ Cσ * Real.exp (-c1Rate τ * (Real.log (N : ℝ)) ^ (τ / 2)) :=
            mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (by nlinarith)) (by positivity) (by positivity))
  have hsuper : ∀ A : ℝ, Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ A * dirichletDensityAt E σ N)
      Filter.atTop (nhds 0) := fun A => by
    set η : ℝ := max 1 (A + 1)
    have hdom := all_tau_stretched_exp_dominates_polylog_rate (τ := τ) (C_eff := 1) (η := η)
      hτ0 (by norm_num) (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
    have hlim : Filter.Tendsto (fun N : ℕ => (2 : ℝ) / Real.log (N : ℝ)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (2 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [Filter.eventually_atTop.mpr ⟨5, fun _ h => h⟩] with N hN
      exact mul_nonneg (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) A)
        (dirichletDensityAt_bounds E σ N).1
    · filter_upwards [hdom, Filter.eventually_atTop.mpr ⟨max 5 (2 ^ (2 * Kσ)), fun _ h => h⟩] with N hdomN hN
      have hlog_ge1 := (cm_log_ge_one_of_ge_five (by exact_mod_cast (le_trans (le_max_left _ _) hN) : (5 : ℝ) ≤ (N : ℝ))).le
      have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
      have h2dom : 6 * (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2)) ≤ 2 / (Real.log (N : ℝ)) ^ η := by
        have h := mul_le_mul_of_nonneg_left hdomN (by norm_num : (0 : ℝ) ≤ 2)
        have hl : 2 * (3 * (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2))) =
            6 * (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2)) := by ring
        have hr : 2 * (1 / (Real.log (N : ℝ)) ^ η) = 2 / (Real.log (N : ℝ)) ^ η := by ring
        linarith
      calc (Real.log (N : ℝ)) ^ A * dirichletDensityAt E σ N
          ≤ (Real.log (N : ℝ)) ^ A * (2 / (Real.log (N : ℝ)) ^ η) :=
            mul_le_mul_of_nonneg_left ((hpure_pow N (le_trans (le_max_right _ _) hN)).trans h2dom) (by positivity)
        _ = 2 * ((Real.log (N : ℝ)) ^ A / (Real.log (N : ℝ)) ^ η) := by ring
        _ = 2 * (Real.log (N : ℝ)) ^ (A - η) := by rw [← Real.rpow_sub hlog_pos]
        _ ≤ 2 * (Real.log (N : ℝ)) ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith [le_max_right 1 (A + 1)])) (by norm_num)
        _ = 2 / Real.log (N : ℝ) := by rw [Real.rpow_neg_one]; ring
  exact ⟨htwo_term, hpure, hall_N, by simpa using hsuper 0, hsuper⟩

/-! ## 5. Family 4: Certified Foils (`3x + 5`, `3x + 3`, `5x + 1`) -/

theorem three_x_plus_five_dyadic_and_dirichlet_trap {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    let E := collatzExceptionalSetC 5 (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))
    (collatzOrbitMinC 5 1 = 1 ∧ collatzOrbitMinC 5 5 = 5 ∧ collatzOrbitMinC 5 19 = 19 ∧ collatzOrbitMinC 5 23 = 23) ∧
    ((1 / 4 : ℝ) ≤ dyadicIntervalDensity E 4 ∧ (1 / 9 : ℝ) ≤ dyadicIntervalDensity E 18) ∧
    ((647 / 2185 : ℝ) ≤ logWeightTail E 2) ∧
    (∀ {N : ℕ}, 23 ≤ N →
      (∀ {σ : ℝ}, 0 ≤ σ → σ < 1 →
        (1 - (2 : ℝ) ^ (-(1 - σ))) * ((5 : ℝ) ^ (-σ) + (19 : ℝ) ^ (-σ) + (23 : ℝ) ^ (-σ)) * (N : ℝ) ^ (-(1 - σ)) ≤
          dirichletDensityAt E σ N) ∧
      ((647 / 2185 : ℝ) / logNorm N ≤ logDensityAt E N) ∧
      (∀ {σ : ℝ}, 1 < σ →
        (1 - (2 : ℝ) ^ (1 - σ)) * ((5 : ℝ) ^ (-σ) + (19 : ℝ) ^ (-σ) + (23 : ℝ) ^ (-σ)) ≤
          dirichletDensityAt E σ N)) := by
  dsimp only
  set E := collatzExceptionalSetC 5 (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))
  have h5 := five_trap_cycle_witnesses_and_lower_bounds
  have ⟨_, hm5, hm19, hm23⟩ := h5.1
  have h5E : 5 ∈ E := ⟨by decide, by dsimp only [E]; rw [hm5]; exact cm_exp_lt_self_of_gt_one (by norm_num) (cm_log_ge_one_of_ge_five (by norm_num)) hτ1⟩
  have h19E : 19 ∈ E := ⟨by decide, by dsimp only [E]; rw [hm19]; exact cm_exp_lt_self_of_gt_one (by norm_num) (cm_log_ge_one_of_ge_five (by norm_num)) hτ1⟩
  have h23E : 23 ∈ E := ⟨by decide, by dsimp only [E]; rw [hm23]; exact cm_exp_lt_self_of_gt_one (by norm_num) (cm_log_ge_one_of_ge_five (by norm_num)) hτ1⟩
  have hdi4 : (1 / 4 : ℝ) ≤ dyadicIntervalDensity E 4 := by
    have hc : 1 ≤ shortIntCount E 4 4 := Finset.card_pos.mpr
      ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, h5E⟩⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by norm_num)
  have hdi18 : (1 / 9 : ℝ) ≤ dyadicIntervalDensity E 18 := by
    have hsub : ({19, 23} : Finset ℕ) ⊆ (shortIntFinset 18 18).filter (· ∈ E) := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, h19E⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, h23E⟩
    have hc : 2 ≤ shortIntCount E 18 18 := le_trans (by decide : 2 ≤ ({19, 23} : Finset ℕ).card) (Finset.card_le_card hsub)
    exact (by norm_num : (1 / 9 : ℝ) = (2 : ℝ) / 18).trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by norm_num))
  have hwt_summ : Summable (fun k : ℕ => ∑ n ∈ dyadicShell E k, (1 : ℝ) / (n : ℝ)) :=
    (unconditional_odd_c_borel_cantelli_tails (c := 5) (by decide) (by decide) hτ0 hτ1).2.1
  have htail_lb : (647 / 2185 : ℝ) ≤ logWeightTail E 2 := by
    have hsum_sh : Summable (fun j : ℕ => ∑ n ∈ dyadicShell E (2 + j), (1 : ℝ) / (n : ℝ)) :=
      hwt_summ.comp_injective (add_right_injective 2)
    have h5m : (5 : ℕ) ∈ dyadicShell E (2 + 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by norm_num, by norm_num⟩, h5E⟩
    have h0 : (1 / 5 : ℝ) ≤ ∑ n ∈ dyadicShell E (2 + 0), (1 : ℝ) / (n : ℝ) :=
      Finset.single_le_sum (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) (fun _ _ => by positivity) h5m
    have h19m : (19 : ℕ) ∈ dyadicShell E (2 + 2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by norm_num, by norm_num⟩, h19E⟩
    have h23m : (23 : ℕ) ∈ dyadicShell E (2 + 2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by norm_num, by norm_num⟩, h23E⟩
    have h2 : (1 / 19 + 1 / 23 : ℝ) ≤ ∑ n ∈ dyadicShell E (2 + 2), (1 : ℝ) / (n : ℝ) := by
      have hsub : ({19, 23} : Finset ℕ) ⊆ dyadicShell E (2 + 2) := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      calc (1 / 19 + 1 / 23 : ℝ) = ∑ n ∈ ({19, 23} : Finset ℕ), (1 : ℝ) / (n : ℝ) := by norm_num
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hpair := hsum_sh.sum_le_tsum ({0, 2} : Finset ℕ) (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 2)] at hpair
    unfold logWeightTail; linarith
  refine ⟨h5.1, ⟨hdi4, hdi18⟩, htail_lb, fun {N} hN => ?_⟩
  have hsub3 : ({5, 19, 23} : Finset ℕ) ⊆ Finset.Ico 1 (N + 1) := fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hwt_lb : ∀ σ : ℝ, (5 : ℝ) ^ (-σ) + (19 : ℝ) ^ (-σ) + (23 : ℝ) ^ (-σ) ≤ dirichletWeight E σ N := fun σ =>
    (by simp [h5E, h19E, h23E]; ring : (5 : ℝ) ^ (-σ) + (19 : ℝ) ^ (-σ) + (23 : ℝ) ^ (-σ) =
      ∑ n ∈ ({5, 19, 23} : Finset ℕ), if n ∈ E then (n : ℝ) ^ (-σ) else 0).trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg hsub3 (fun _ _ _ => by split_ifs <;> positivity))
  refine ⟨fun {σ} hσ0 hσ1 => ?_, ?_, fun {σ} hσ => ?_⟩
  · have hnorm_ub := (dirichletNorm_bounds_sub_one hσ0 hσ1 (by omega : 1 ≤ N)).2
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    exact (by rw [Real.rpow_neg hN_pos.le, div_div_eq_mul_div, div_eq_mul_inv]; ring :
      (1 - (2 : ℝ) ^ (-(1 - σ))) * ((5 : ℝ) ^ (-σ) + (19 : ℝ) ^ (-σ) + (23 : ℝ) ^ (-σ)) * (N : ℝ) ^ (-(1 - σ)) =
        ((5 : ℝ) ^ (-σ) + (19 : ℝ) ^ (-σ) + (23 : ℝ) ^ (-σ)) / ((N : ℝ) ^ (1 - σ) / (1 - (2 : ℝ) ^ (-(1 - σ))))).trans_le
      (div_le_div₀ (dirichletWeight_nonneg _ _ _) (hwt_lb σ) (dirichletNorm_pos σ (by omega)) hnorm_ub)
  · have h := (h5.2 hτ0 hτ1 hN).2.2.1; rwa [show (1 / 5 + 1 / 19 + 1 / 23 : ℝ) = 647 / 2185 by norm_num] at h
  · exact (by rw [div_div_eq_mul_div, div_one]; ring :
      (1 - (2 : ℝ) ^ (1 - σ)) * ((5 : ℝ) ^ (-σ) + (19 : ℝ) ^ (-σ) + (23 : ℝ) ^ (-σ)) =
        ((5 : ℝ) ^ (-σ) + (19 : ℝ) ^ (-σ) + (23 : ℝ) ^ (-σ)) / (1 / (1 - (2 : ℝ) ^ (1 - σ)))).trans_le
      (div_le_div₀ (dirichletWeight_nonneg _ _ _) (hwt_lb σ) (dirichletNorm_pos σ (by omega))
        (dirichletNorm_upper_super_one hσ N))

theorem three_x_plus_three_dyadic_and_dirichlet_ideal :
    let E3 := collatzExceptionalSetC 3 (fun _ => (2 : ℝ))
    (∀ k : ℕ, 2 ≤ k → (1 / 4 : ℝ) ≤ dyadicShellDensity E3 k) ∧
    ¬ HasDyadicShellDecay E3 ∧ ¬ Summable (dyadicShellDensity E3) ∧
    (∀ {σ : ℝ}, 0 ≤ σ → σ < 1 → ∀ {N : ℕ}, 3 ≤ N →
      (1 - (2 : ℝ) ^ (-(1 - σ))) / 6 ≤ dirichletDensityAt E3 σ N) ∧
    (∀ {τ : ℝ}, 0 < τ → τ < 1 →
      3 ∈ collatzExceptionalSetC 3 (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))) := by
  dsimp only
  set E3 := collatzExceptionalSetC 3 (fun _ => (2 : ℝ))
  have hmin := three_x_plus_three_invariant_ideal_obstruction.2.1
  have hmem3 : ∀ m : ℕ, 1 ≤ m → 3 * m ∈ E3 := fun m hm =>
    ⟨by omega, by show (2 : ℝ) < (collatzOrbitMinC 3 (3 * m) : ℝ); exact_mod_cast (show 2 < collatzOrbitMinC 3 (3 * m) by have := (hmin m hm).1; omega)⟩
  have hshell_lb : ∀ k : ℕ, 2 ≤ k → (1 / 4 : ℝ) ≤ dyadicShellDensity E3 k := fun k hk => by
    set q := (2 ^ k + 2) / 3
    let img := (Finset.range (2 ^ k / 4)).image (fun m => 3 * (q + m))
    have h4 : 4 ∣ 2 ^ k := by rw [show k = 2 + (k - 2) by omega, pow_add]; exact dvd_mul_right 4 _
    have h2k4 : 2 ^ k = 4 * (2 ^ k / 4) := (Nat.mul_div_cancel' h4).symm
    have hsub : img ⊆ dyadicShell E3 k := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
      have := Finset.mem_range.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp only [q]; omega,
        by rw [pow_succ]; dsimp only [q] at *; omega⟩, hmem3 (q + m) (by omega)⟩
    have hcard : 2 ^ k / 4 ≤ (dyadicShell E3 k).card := by
      have hinj : Function.Injective (fun m : ℕ => 3 * (q + m)) := fun _ _ h => by dsimp only at h; omega
      rw [← Finset.card_range (2 ^ k / 4), ← Finset.card_image_of_injective _ hinj]
      exact Finset.card_le_card hsub
    have hcast : (2 : ℝ) ^ k ≤ 4 * ((dyadicShell E3 k).card : ℝ) := by
      exact_mod_cast (calc 2 ^ k = 4 * (2 ^ k / 4) := h2k4
        _ ≤ 4 * (dyadicShell E3 k).card := Nat.mul_le_mul_left 4 hcard)
    unfold dyadicShellDensity; rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]; linarith
  have hnot_dec : ¬ HasDyadicShellDecay E3 := fun hdec => by
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hdec (1 / 8) (by norm_num)
    have h1 := hK (max K 2) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by unfold dyadicShellDensity; positivity)] at h1
    linarith [hshell_lb (max K 2) (le_max_right _ _)]
  have hdir_lb : ∀ {σ : ℝ}, 0 ≤ σ → σ < 1 → ∀ {N : ℕ}, 3 ≤ N →
      (1 - (2 : ℝ) ^ (-(1 - σ))) / 6 ≤ dirichletDensityAt E3 σ N := fun {σ} hσ0 hσ1 {N} hN => by
    set W := dirichletWeight E3 σ N
    have hW_ge : (3 : ℝ) ^ (-σ) ≤ W :=
      (by simp [hmem3 1 le_rfl] : (3 : ℝ) ^ (-σ) = if (3 : ℕ) ∈ E3 then ((3 : ℕ) : ℝ) ^ (-σ) else 0).trans_le
        (Finset.single_le_sum (f := fun n : ℕ => if n ∈ E3 then (n : ℝ) ^ (-σ) else 0)
          (fun _ _ => by split_ifs <;> positivity) (Finset.mem_Ico.mpr ⟨by decide, by omega⟩))
    have h3_lo : (1 / 3 : ℝ) ≤ (3 : ℝ) ^ (-σ) :=
      (by norm_num : (1 / 3 : ℝ) = (3 : ℝ) ^ (-1 : ℝ)).trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have hsum_ge3 : ∑ n ∈ Finset.Ico 3 (N + 1), (n : ℝ) ^ (-σ) ≤ 3 * W := by
      have hmaps : ∀ n ∈ Finset.Ico 3 (N + 1), n / 3 ∈ Finset.Icc 1 (N / 3) := fun n hn => by
        rw [Finset.mem_Ico] at hn; exact Finset.mem_Icc.mpr ⟨by omega, Nat.div_le_div_right (by omega)⟩
      have hpt : ∑ n ∈ Finset.Ico 3 (N + 1), (n : ℝ) ^ (-σ) ≤ ∑ n ∈ Finset.Ico 3 (N + 1), ((3 * (n / 3) : ℕ) : ℝ) ^ (-σ) :=
        Finset.sum_le_sum fun n hn => Real.rpow_le_rpow_of_nonpos
          (by exact_mod_cast (show 0 < 3 * (n / 3) by have := (Finset.mem_Ico.mp hn).1; omega))
          (by exact_mod_cast (show 3 * (n / 3) ≤ n by omega)) (by linarith)
      have hgrp : ∑ n ∈ Finset.Ico 3 (N + 1), ((3 * (n / 3) : ℕ) : ℝ) ^ (-σ) ≤
          3 * ∑ m ∈ Finset.Icc 1 (N / 3), ((3 * m : ℕ) : ℝ) ^ (-σ) := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
        refine Finset.sum_le_sum fun m _ => ?_
        rw [Finset.sum_congr rfl (fun n hn => by rw [(Finset.mem_filter.mp hn).2]), Finset.sum_const, nsmul_eq_mul]
        have hcard : ((Finset.Ico 3 (N + 1)).filter (fun n => n / 3 = m)).card ≤ 3 :=
          (Finset.card_le_card (fun n hn => by have := (Finset.mem_filter.mp hn).2; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            : _ ⊆ Finset.Ico (3 * m) (3 * m + 3))).trans_eq (by simp)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      have hW_sub : ∑ m ∈ Finset.Icc 1 (N / 3), ((3 * m : ℕ) : ℝ) ^ (-σ) ≤ W := by
        let img := (Finset.Icc 1 (N / 3)).image (fun m => 3 * m)
        have hsub : img ⊆ Finset.Ico 1 (N + 1) := fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
          have ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        calc ∑ m ∈ Finset.Icc 1 (N / 3), ((3 * m : ℕ) : ℝ) ^ (-σ)
            = ∑ x ∈ img, if x ∈ E3 then (x : ℝ) ^ (-σ) else 0 := by
              rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
              exact Finset.sum_congr rfl fun m hm => by simp [hmem3 m (Finset.mem_Icc.mp hm).1]
          _ ≤ W := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by split_ifs <;> positivity)
      exact hpt.trans (hgrp.trans (mul_le_mul_of_nonneg_left hW_sub (by norm_num)))
    have hhead : ∑ n ∈ Finset.Ico (1 : ℕ) 3, (n : ℝ) ^ (-σ) ≤ 2 := by
      rw [show Finset.Ico (1 : ℕ) 3 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
      simp only [Nat.cast_one, Real.one_rpow, Nat.cast_ofNat]
      linarith [Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2) (by linarith : -σ ≤ 0)]
    have hnorm_le : dirichletNorm σ N ≤ 9 * W := by
      have hsp := (Finset.sum_Ico_consecutive (fun n : ℕ => (n : ℝ) ^ (-σ)) (by decide : 1 ≤ 3) (by omega : 3 ≤ N + 1)).symm
      unfold dirichletNorm; linarith
    have h19 : (1 / 9 : ℝ) ≤ dirichletDensityAt E3 σ N := by
      unfold dirichletDensityAt; rw [le_div_iff₀ (dirichletNorm_pos σ (by omega))]; linarith
    have h2 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 - σ)) :=
      (by norm_num : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ)).trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    linarith
  have h3_in : ∀ {τ : ℝ}, 0 < τ → τ < 1 →
      3 ∈ collatzExceptionalSetC 3 (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ)) := fun _hτ0 hτ1 =>
    ⟨by decide, (cm_exp_lt_self_of_gt_one (by norm_num)
      (by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) exp_one_lt_three) hτ1).trans_le
      (by exact_mod_cast (hmin 1 le_rfl).1)⟩
  exact ⟨hshell_lb, hnot_dec, fun hs => hnot_dec hs.tendsto_atTop_zero, hdir_lb, h3_in⟩

theorem five_x_plus_one_foil_dyadic_witness :
    (1 < (5 : ℝ) / 4 ∧ 0 < (1 / 2 : ℝ) * Real.log (5 / 4)) ∧
    (fiveShortcut^[5] 1 = 1 ∧ fiveShortcut^[7] 13 = 13) ∧
    (∀ {τ : ℝ}, 0 < τ → τ < 1 → Real.exp ((Real.log (13 : ℝ)) ^ τ) < 13) :=
  ⟨five_x_plus_one_positive_drift_foil.1, five_x_plus_one_positive_drift_foil.2,
    fun _hτ0 hτ1 => cm_exp_lt_self_of_gt_one (by norm_num) (cm_log_ge_one_of_ge_five (by norm_num)) hτ1⟩

/-! ## 6. Principal Declaration `#305` (`0` Axioms, Zero `PT #298` Dependence) -/

/-- **Principal Declaration `#305` (`0` Axioms, zero dependence on `PT #298`):**
unconditional two-shell dyadic-interval rates, summable dyadic Borel-Cantelli and harmonic
tails, blowup-free Dirichlet density rates (`σ ∈ [0, 1)`) with `sparseDyadicUnion` sharpness,
certified `3x + 5` / `3x + 3` / `5x + 1` foils, and `collatz_conjecture_closed = false`. -/
theorem odd_c_quant_dyadic_shell_and_dirichlet_density_core :
    (∀ {τ : ℝ}, 0 < τ → τ < 1 →
      (1 / 4 : ℝ) < c1Rate τ ∧ c1Rate τ < 1 ∧ (1 / 2 : ℝ) < cShOfTau τ ∧ cShOfTau τ < 1 ∧ c1Rate τ < cShOfTau τ) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 → ∀ {τ : ℝ}, 0 < τ → τ < 1 →
      let E := collatzExceptionalSetC c (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))
      let K₀ := allTauShellThreshold c τ
      (∀ N : ℕ, 2 ^ K₀ ≤ N →
        dyadicIntervalDensity E N ≤ 3 * (2 : ℝ) ^ (-((Nat.log 2 N : ℕ) : ℝ) ^ (τ / 2)) ∧
          dyadicIntervalDensity E N ≤ 3 * Real.exp (-cShOfTau τ * (Real.log (N : ℝ)) ^ (τ / 2))) ∧
      (∀ N : ℕ, 2 ^ (2 * K₀) ≤ N →
        dyadicIntervalDensity E N ≤ 6 * Real.exp (-c1Rate τ * (Real.log (N : ℝ)) ^ (τ / 2)))) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 → ∀ {τ : ℝ}, 0 < τ → τ < 1 →
      let E := collatzExceptionalSetC c (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))
      let K₀ := allTauShellThreshold c τ
      Summable (dyadicShellDensity E) ∧ Summable (fun k : ℕ => ∑ n ∈ dyadicShell E k, (1 : ℝ) / (n : ℝ)) ∧
      Summable (fun k : ℕ => natDensity E (2 ^ k)) ∧
      (∀ K : ℕ, K₀ ≤ K →
        (∑' j : ℕ, dyadicShellDensity E (K + j)) ≤ (2 / (K : ℝ)) * Real.exp (-cBcShell * (K : ℝ) ^ (τ / 2)) ∧
          (∑' j : ℕ, dyadicShellDensity E (K + j)) ≤ Real.exp (-cBcShell * (K : ℝ) ^ (τ / 2)) ∧
          logWeightTail E K ≤ (2 / (K : ℝ)) * Real.exp (-cBcShell * (K : ℝ) ^ (τ / 2))) ∧
      (∀ K : ℕ, 2 * K₀ ≤ K →
        (∑' j : ℕ, natDensity E (2 ^ (K + j))) ≤ (12 / ((K / 2 : ℕ) : ℝ)) * Real.exp (-cBcNat τ * (K : ℝ) ^ (τ / 2)) ∧
          (∑' j : ℕ, natDensity E (2 ^ (K + j))) ≤ Real.exp (-cBcNat τ * (K : ℝ) ^ (τ / 2))) ∧
      (∀ N : ℕ, logWeight E N ≤ ((K₀ + 1 : ℕ) : ℝ)) ∧
      (∀ K N : ℕ, K₀ ≤ K → 2 ^ K ≤ N →
        0 ≤ logDensityAt E N - logWeight E (2 ^ K - 1) / logNorm N ∧
          logDensityAt E N - logWeight E (2 ^ K - 1) / logNorm N ≤
            (4 / ((K : ℝ) * (Nat.log 2 N : ℝ))) * Real.exp (-cBcShell * (K : ℝ) ^ (τ / 2)))) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 → ∀ {τ σ : ℝ}, 0 < τ → τ < 1 → 0 ≤ σ → σ < 1 →
      let E := collatzExceptionalSetC c (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))
      let K₀ := allTauShellThreshold c τ
      let Kσ := dirichletShellThreshold c τ σ
      let Cσ := max (6 : ℝ) (Real.exp (c1Rate τ * (Real.log ((2 ^ (2 * Kσ) : ℕ) : ℝ)) ^ (τ / 2)))
      (∀ N : ℕ, 2 ^ (2 * K₀) ≤ N → dirichletDensityAt E σ N ≤
          2 * (N : ℝ) ^ (-((1 - σ) / 3)) + 4 * Real.exp (-c1Rate τ * (Real.log (N : ℝ)) ^ (τ / 2))) ∧
      (∀ N : ℕ, 2 ^ (2 * Kσ) ≤ N → dirichletDensityAt E σ N ≤ 6 * Real.exp (-c1Rate τ * (Real.log (N : ℝ)) ^ (τ / 2))) ∧
      (∀ N : ℕ, 1 ≤ N → dirichletDensityAt E σ N ≤ Cσ * Real.exp (-c1Rate τ * (Real.log (N : ℝ)) ^ (τ / 2))) ∧
      Filter.Tendsto (dirichletDensityAt E σ) Filter.atTop (nhds 0) ∧
      (∀ A : ℝ, Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ A * dirichletDensityAt E σ N)
        Filter.atTop (nhds 0))) ∧
    (∀ {σ : ℝ}, 0 ≤ σ → σ < 1 → ∀ j : ℕ,
      (1 - (2 : ℝ) ^ (-(1 - σ))) / (2 : ℝ) ^ σ ≤ dirichletDensityAt sparseDyadicUnion σ (2 ^ (2 ^ j + 1) - 1) ∧
        0 < (1 - (2 : ℝ) ^ (-(1 - σ))) / (2 : ℝ) ^ σ) ∧
    (∀ {τ : ℝ}, 0 < τ → τ < 1 →
      let E := collatzExceptionalSetC 5 (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))
      (collatzOrbitMinC 5 1 = 1 ∧ collatzOrbitMinC 5 5 = 5 ∧ collatzOrbitMinC 5 19 = 19 ∧ collatzOrbitMinC 5 23 = 23) ∧
      ((1 / 4 : ℝ) ≤ dyadicIntervalDensity E 4 ∧ (1 / 9 : ℝ) ≤ dyadicIntervalDensity E 18) ∧
      ((647 / 2185 : ℝ) ≤ logWeightTail E 2) ∧
      (∀ {N : ℕ}, 23 ≤ N →
        (∀ {σ : ℝ}, 0 ≤ σ → σ < 1 →
          (1 - (2 : ℝ) ^ (-(1 - σ))) * ((5 : ℝ) ^ (-σ) + (19 : ℝ) ^ (-σ) + (23 : ℝ) ^ (-σ)) * (N : ℝ) ^ (-(1 - σ)) ≤
            dirichletDensityAt E σ N) ∧
        ((647 / 2185 : ℝ) / logNorm N ≤ logDensityAt E N) ∧
        (∀ {σ : ℝ}, 1 < σ →
          (1 - (2 : ℝ) ^ (1 - σ)) * ((5 : ℝ) ^ (-σ) + (19 : ℝ) ^ (-σ) + (23 : ℝ) ^ (-σ)) ≤
            dirichletDensityAt E σ N))) ∧
    (let E3 := collatzExceptionalSetC 3 (fun _ => (2 : ℝ));
      (∀ k : ℕ, 2 ≤ k → (1 / 4 : ℝ) ≤ dyadicShellDensity E3 k) ∧
      ¬ HasDyadicShellDecay E3 ∧ ¬ Summable (dyadicShellDensity E3) ∧
      (∀ {σ : ℝ}, 0 ≤ σ → σ < 1 → ∀ {N : ℕ}, 3 ≤ N → (1 - (2 : ℝ) ^ (-(1 - σ))) / 6 ≤ dirichletDensityAt E3 σ N) ∧
      (∀ {τ : ℝ}, 0 < τ → τ < 1 → 3 ∈ collatzExceptionalSetC 3 (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ)))) ∧
    ((1 < (5 : ℝ) / 4 ∧ 0 < (1 / 2 : ℝ) * Real.log (5 / 4)) ∧
      (fiveShortcut^[5] 1 = 1 ∧ fiveShortcut^[7] 13 = 13) ∧
      (∀ {τ : ℝ}, 0 < τ → τ < 1 → Real.exp ((Real.log (13 : ℝ)) ^ τ) < 13)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun hτ0 hτ1 => decay_constants_bounds hτ0 hτ1,
   fun hc hc3 _ hτ0 hτ1 => unconditional_odd_c_dyadic_interval_rate hc hc3 hτ0 hτ1,
   fun hc hc3 _ hτ0 hτ1 => unconditional_odd_c_borel_cantelli_tails hc hc3 hτ0 hτ1,
   fun hc hc3 _ _ hτ0 hτ1 hσ0 hσ1 => unconditional_odd_c_dirichlet_density_rate hc hc3 hτ0 hτ1 hσ0 hσ1,
   fun hσ0 hσ1 j => sparseDyadicUnion_dirichlet_barrier hσ0 hσ1 j,
   fun hτ0 hτ1 => three_x_plus_five_dyadic_and_dirichlet_trap hτ0 hτ1,
   three_x_plus_three_dyadic_and_dirichlet_ideal,
   five_x_plus_one_foil_dyadic_witness,
   ⟨false, rfl⟩⟩

end PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityCore

/- APAF Bioinformatics | OddCQuantDyadicShellAndDirichletDensityCore.lean | Approved | 2026-12-27 -/
