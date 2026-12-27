/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCDoubleExpAndCriticalL2EndpointCore

/-!
# Unconditional Polynomial-in-`log N` Subexponential Natural-Density Rates (`PT #300`)

Upgrades `PT #256`'s unconditional finite-`N` natural-density rate for
`f(n) = exp((log n)^(1/4))` from `O_r(1 / (log (log N))^r)` to a polynomial-in-`log N` rate
`natDensity E_c(f) N ≤ C_eff / (log N)^η` (with explicit `η ∈ (0, 1]`, `C_eff > 0`, `N₀ ≥ 16`)
for every odd `c : ℕ` with `c % 3 ≠ 0`, and more generally for every
`f(n) = exp((log n)^τ)` with `τ ∈ (0, 1/2]` and every critical transfer exponent `p ∈ (1, 2)`:

1. **`odd_c_explicit_critical_lp_finite_N_nat_density_rate`**:
   Couples `odd_c_quantitative_log_density_rate_of_stabilization` (discharged unconditionally via
   `PT #298`'s `tao_twisted_proposition_1_17_uncond`) with `PT #255`'s finite-shell sharp critical
   `L^p` (`p ∈ (1, 2)`) transfer and `quantitative_dyadic_shell_to_finite_natDensity_bound`.
2. **`odd_c_subexp_tau_polylog_nat_density_rate`**:
   For every odd `c ≥ 1` (`3 ∤ c`), every `p ∈ (1, 2)`, and every `τ ∈ (0, 1/2]`, proves
   `natDensity (collatzExceptionalSetC (c : ℤ) (fun n => exp ((log n)^τ))) N ≤ C_eff / (log N)^η`
   for all `N ≥ N₀`.
3. **`odd_c_subexp_quarter_polylog_nat_density_rate`**:
   Specialises to `τ = 1/4`, `p = 3/2` (`1 - 1/p = 1/3`, `γ = 1/576`), yielding the unconditional
   `C_eff / (log N)^η` finite-`N` bound for `f(n) = exp((log n)^(1/4))`.
4. **`polylog_rate_dominates_loglog_rate`**:
   Shows `C_eff / (log N)^η ≤ 1 / (log (log N))^r` eventually for every `r ≥ 1`.
5. **`odd_c_quant_polylog_subexp_nat_density_rate_core`** (`PT #300`):
   Principal zero-premise verification bundle uniting items 2--4 with `3x + 5` trap-cycle
   witnesses `{1, 19, 23}`, `c = 3` degeneracy witness, and `collatz_conjecture_closed = false`.

Honest scope: `collatz_conjecture_closed = false`. Natural-density-`1` theorems and quantitative
finite-`N` rates do not exclude zero-density cycles or divergent orbits.
-/

namespace PostTaoBridge.OddCQuantPolyLogSubexpNatDensityRateCore

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.OrliczGreenTauberianBridge
open PostTaoBridge.QuantitativeErgodicNaturalDensityRateCore
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCLogAveragingPassOptBase
open PostTaoBridge.OddCLogAveragingOddShellsAndBijectionCore
open PostTaoBridge.OddCFirstPassageStabilizationMainCore
open PostTaoBridge.OddCPreExhaustionGreenBase
open PostTaoBridge.OddCPeriodicSeedFrontierCore
open PostTaoBridge.OddCSuperOrliczNaturalDensityCore
open PostTaoBridge.OddCSharpCriticalLpTransferCore
open PostTaoBridge.OddCSection7WallCoordinatesBase
open PostTaoBridge.OddCSection7Proposition117Core
open PostTaoBridge.OddCTwistedProposition117Core
open PostTaoBridge.OddCDoubleExpAndCriticalL2EndpointCore

noncomputable section

/-! ## 1. Elementary Polynomial-vs-Exponential Helpers -/

private lemma polylog_pow_rem_le_inv {K : ℕ} (hK : 16000 ≤ K) :
    (K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - K / 4) / 2000) ≤ (16000 : ℝ) ^ 3 / (K : ℝ) := by
  set q := K / 16000
  have hK_le : K ≤ 16000 * (q + 1) := by omega
  have hq_pow : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
  have hK_R : (K : ℝ) ≤ 16000 * (2 : ℝ) ^ q := by
    exact_mod_cast (hK_le.trans (Nat.mul_le_mul_left 16000 hq_pow))
  have hK_cube : (K : ℝ) ^ 3 ≤ (16000 : ℝ) ^ 3 * (2 : ℝ) ^ (3 * q) := by
    calc (K : ℝ) ^ 3 ≤ (16000 * (2 : ℝ) ^ q) ^ 3 := pow_le_pow_left₀ (by positivity) hK_R 3
      _ = (16000 : ℝ) ^ 3 * ((2 : ℝ) ^ q) ^ 3 := by ring
      _ = (16000 : ℝ) ^ 3 * (2 : ℝ) ^ (3 * q) := by rw [← pow_mul, mul_comm q 3]
  have hden : (2 : ℝ) ^ (3 * q) ≤ (2 : ℝ) ^ ((K - K / 4) / 2000) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hcube_div : (K : ℝ) ^ 3 / (2 : ℝ) ^ ((K - K / 4) / 2000) ≤ (16000 : ℝ) ^ 3 := by
    calc (K : ℝ) ^ 3 / (2 : ℝ) ^ ((K - K / 4) / 2000)
        ≤ ((16000 : ℝ) ^ 3 * (2 : ℝ) ^ (3 * q)) / (2 : ℝ) ^ (3 * q) :=
          div_le_div₀ (by positivity) hK_cube (by positivity) hden
      _ = (16000 : ℝ) ^ 3 := by
          field_simp [show (2 : ℝ) ^ (3 * q) ≠ 0 by positivity]
  rw [div_le_div_iff₀ (by positivity) hK_pos]
  have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((K - K / 4) / 2000))).mp hcube_div
  nlinarith

private lemma polylog_quarter_tail_le_inv {K : ℕ} (hK : 16000 ≤ K) :
    (2 : ℝ) / (2 : ℝ) ^ (K / 4) ≤ 16 / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hnat : K ≤ 8 * 2 ^ (K / 4) := by
    have h1 : K ≤ 4 * (K / 4 + 1) := by omega
    have h2 : K / 4 + 1 ≤ 2 * (K / 4) := by omega
    have h3 : K / 4 ≤ 2 ^ (K / 4) := Nat.lt_two_pow_self.le
    calc K ≤ 4 * (2 * (K / 4)) := h1.trans (Nat.mul_le_mul_left 4 h2)
      _ = 8 * (K / 4) := by ring
      _ ≤ 8 * 2 ^ (K / 4) := Nat.mul_le_mul_left 8 h3
  have hR : (K : ℝ) ≤ 8 * (2 : ℝ) ^ (K / 4) := by exact_mod_cast hnat
  rw [div_le_div_iff₀ (by positivity) hK_pos]
  linarith

private lemma polylog_half_pow_le_rpow_neg {K : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη1 : η ≤ 1) :
    (1 / 2 : ℝ) ^ K ≤ (K : ℝ) ^ (-η) := by
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hpow : (K : ℝ) ^ η ≤ (2 : ℝ) ^ K := by
    calc (K : ℝ) ^ η ≤ (K : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK_ge1 hη1
      _ = (K : ℝ) := Real.rpow_one _
      _ ≤ (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self.le
  rw [one_div, inv_pow, Real.rpow_neg hK_pos.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hK_pos η) hpow

private lemma polylog_exp_sqrt_cap {α : ℝ} (hα : 1 < α) :
    ∃ K_cap : ℕ, 16000 ≤ K_cap ∧ ∀ K : ℕ, K_cap ≤ K →
      Real.exp (α * Real.sqrt (K : ℝ)) + 2 ≤ (2 : ℝ) ^ (K / 2) := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  let S : ℝ := max 16 (16 * α)
  refine ⟨max 16000 (Nat.ceil (S ^ 2) + 4), le_max_left _ _, fun K hK => ?_⟩
  have hS_sq : S ^ 2 ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (S ^ 2) ≤ K))
  have hS_le : S ≤ Real.sqrt (K : ℝ) :=
    (Real.le_sqrt (le_trans (by norm_num) (le_max_left _ _)) (by positivity)).mpr hS_sq
  have hK_half : (K : ℝ) / 4 ≤ ((K / 2 : ℕ) : ℝ) := by
    have hK16 : (16000 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hK)
    have hdiv : (K : ℝ) ≤ 2 * ((K / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show K ≤ 2 * (K / 2) + 1 by omega)
    linarith
  have hα_ge1 : (1 : ℝ) ≤ α * Real.sqrt (K : ℝ) := by
    have : 16 ≤ Real.sqrt (K : ℝ) := le_trans (le_max_left _ _) hS_le
    nlinarith
  have hexp_le : α * Real.sqrt (K : ℝ) + 1 ≤ ((K / 2 : ℕ) : ℝ) * Real.log 2 := by
    have h1 : 16 * α ≤ Real.sqrt (K : ℝ) := le_trans (le_max_right _ _) hS_le
    have hsq : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) := Real.mul_self_sqrt (by positivity)
    have hK8 : (K : ℝ) / 8 ≤ ((K / 2 : ℕ) : ℝ) * Real.log 2 := by nlinarith
    nlinarith
  have hpow_ge : Real.exp (α * Real.sqrt (K : ℝ) + 1) ≤ (2 : ℝ) ^ (K / 2) := by
    have he := Real.exp_le_exp.mpr hexp_le
    rwa [← Real.log_pow, Real.exp_log (by positivity)] at he
  have h2_le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hge2 : (2 : ℝ) ≤ Real.exp (α * Real.sqrt (K : ℝ)) :=
    h2_le.trans (Real.exp_le_exp.mpr hα_ge1)
  calc Real.exp (α * Real.sqrt (K : ℝ)) + 2
      ≤ Real.exp (α * Real.sqrt (K : ℝ)) * 2 := by linarith
    _ ≤ Real.exp (α * Real.sqrt (K : ℝ)) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left h2_le (Real.exp_pos _).le
    _ = Real.exp (α * Real.sqrt (K : ℝ) + 1) := (Real.exp_add _ _).symm
    _ ≤ (2 : ℝ) ^ (K / 2) := hpow_ge

private lemma polylog_log2_le_one : Real.log 2 ≤ 1 := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  simpa [Real.log_exp] using Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2e

/-! ## 2. Unconditional Finite-`N` Critical `L^p` Transfer Rate -/

/-- Couples `odd_c_quantitative_log_density_rate_of_stabilization` (unconditionally discharged by
`PT #298`) with `PT #255`'s sharp critical `L^p` (`p ∈ (1, 2)`) full dyadic-shell transfer and
`quantitative_dyadic_shell_to_finite_natDensity_bound`, giving explicit finite-`N` bounds for
every odd `c : ℕ` (`3 ∤ c`), every `p ∈ (1, 2)`, and every diverging `f : ℕ → ℝ`. -/
theorem odd_c_explicit_critical_lp_finite_N_nat_density_rate
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2)
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    let γ : ℝ := (2 - p) / (128 * p ^ 2)
    ∃ (K₀ : ℕ) (C_p C_tail C₁ C₂ β : ℝ),
      16000 ≤ K₀ ∧ 0 < C_p ∧ 0 < C_tail ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < β ∧
      let h : ℕ → ℝ := fun K => min (monoNatEnvelope f (2 ^ K)) (Real.exp (Real.sqrt (K : ℝ)))
      let δ : ℕ → ℝ := fun K => C₁ * (Real.log (h K)) ^ (-β) + C₂ / Real.sqrt (K : ℝ)
      let g : ℕ → ℝ := fun K =>
        2 * C_p * (δ K) ^ (1 - 1 / p) +
          2 * C_tail * (2 : ℝ) ^ γ * (K : ℝ) ^ (-γ) +
          (2 * (16000 : ℝ) ^ 3 + 16) / (K : ℝ)
      (∀ K : ℕ, K₀ ≤ K →
        dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K ≤ g K) ∧
      (∀ N : ℕ, 2 ^ (2 * K₀) ≤ N →
        let L := Nat.log 2 N
        natDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) N ≤
          2 * g (L / 2) + (1 / 2 : ℝ) ^ (L - L / 2)) := by
  intro γ
  have hγ_pos : 0 < γ := div_pos (by linarith) (by positivity)
  have h1mp_pos : 0 < 1 - 1 / p := by
    have : 1 / p < 1 := (div_lt_one (by linarith)).mpr hp1
    linarith
  obtain ⟨hStab, _⟩ :=
    odd_c_syracuse_first_passage_stabilization_core tao_twisted_proposition_1_17_uncond hc_odd hc3
  obtain ⟨α, β, C₁, X₁, hα, hβ, hC₁, hX₁_e4, hlog_rate⟩ :=
    odd_c_quantitative_log_density_rate_of_stabilization hc_odd hStab
  obtain ⟨K_base, hKbase, C_p, hCp_pos, C_tail, hCtail_pos, hlp⟩ :=
    odd_c_unconditional_critical_lp_full_dyadic_shell_transfer_bound
      tao_twisted_proposition_1_17_uncond p hp1 hp2
  obtain ⟨hmono_env, _, htend_env⟩ := monoNatEnvelope_monotone_and_exceptional_subset f
  obtain ⟨K_f, hKf⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp (htend_env hf) X₁)
  obtain ⟨K_X1, hKX1⟩ : ∃ K_X1 : ℕ, X₁ ≤ Real.exp (Real.sqrt (K_X1 : ℝ)) := by
    refine ⟨Nat.ceil ((Real.log X₁) ^ 2), ?_⟩
    have hlog_nn : 0 ≤ Real.log X₁ := by
      have : 4 ≤ Real.log X₁ := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) hX₁_e4
      linarith
    have hsq : Real.log X₁ ≤ Real.sqrt ((Nat.ceil ((Real.log X₁) ^ 2) : ℕ) : ℝ) :=
      (Real.le_sqrt hlog_nn (by positivity)).mpr (Nat.le_ceil _)
    have hpos : 0 < X₁ := lt_of_lt_of_le (Real.exp_pos 4) hX₁_e4
    simpa [Real.exp_log hpos] using Real.exp_le_exp.mpr hsq
  obtain ⟨K_cap, hKcap16, hKcap⟩ := polylog_exp_sqrt_cap hα
  let K₀ : ℕ := max (max (max K_f K_X1) K_cap) (2 * max (oddCPreExhaustionFloor c) K_base)
  let C₂ : ℝ := 20 * (α + 1)
  refine ⟨K₀, C_p, C_tail, C₁, C₂, β,
    le_trans hKcap16 (le_trans (le_max_right _ _) (le_max_left _ _)),
    hCp_pos, hCtail_pos, hC₁, by positivity, hβ, ?_⟩
  intro h δ g
  have hh_ge_X1 : ∀ K : ℕ, K₀ ≤ K → X₁ ≤ h K := fun K hK => by
    have hK_f : K_f ≤ K := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_max_left _ _)) hK
    have hK_X : K_X1 ≤ K := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_max_left _ _)) hK
    exact le_min (hKf (2 ^ K) (le_trans hK_f Nat.lt_two_pow_self.le))
      (hKX1.trans (Real.exp_le_exp.mpr (Real.sqrt_le_sqrt (by exact_mod_cast hK_X))))
  have hh_mono : ∀ K₁ K₂ : ℕ, K₁ ≤ K₂ → h K₁ ≤ h K₂ := fun K₁ K₂ hle =>
    min_le_min (hmono_env (Nat.pow_le_pow_right (by decide) hle))
      (Real.exp_le_exp.mpr (Real.sqrt_le_sqrt (by exact_mod_cast hle)))
  have hlogh_ge4 : ∀ K : ℕ, K₀ ≤ K → 4 ≤ Real.log (h K) := fun K hK => by
    have h1 := Real.log_le_log (Real.exp_pos 4) (le_trans hX₁_e4 (hh_ge_X1 K hK))
    rwa [Real.log_exp] at h1
  have hK16_of : ∀ K : ℕ, K₀ ≤ K → 16000 ≤ K := fun K hK =>
    le_trans hKcap16 (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hK))
  have hδ_pos : ∀ K : ℕ, K₀ ≤ K → 0 < δ K := fun K hK => by
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by have := hK16_of K hK; omega)
    have hlog_pos : 0 < Real.log (h K) := by linarith [hlogh_ge4 K hK]
    dsimp [δ]; positivity
  have hδ_anti : ∀ K₁ K₂ : ℕ, K₀ ≤ K₁ → K₁ ≤ K₂ → δ K₂ ≤ δ K₁ := fun K₁ K₂ hK1 hle => by
    have hlog1 : 0 < Real.log (h K₁) := by linarith [hlogh_ge4 K₁ hK1]
    have hh_pos1 : 0 < h K₁ := lt_of_lt_of_le (Real.exp_pos 4) (le_trans hX₁_e4 (hh_ge_X1 K₁ hK1))
    have hterm1 : C₁ * (Real.log (h K₂)) ^ (-β) ≤ C₁ * (Real.log (h K₁)) ^ (-β) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hlog1 (Real.log_le_log hh_pos1 (hh_mono K₁ K₂ hle)) (by linarith))
        hC₁.le
    have hsqrt_pos1 : 0 < Real.sqrt (K₁ : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < K₁ by have := hK16_of K₁ hK1; omega))
    have hterm2 : C₂ / Real.sqrt (K₂ : ℝ) ≤ C₂ / Real.sqrt (K₁ : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hsqrt_pos1
        (Real.sqrt_le_sqrt (by exact_mod_cast hle))
    dsimp [δ]; linarith
  have hg_nn : ∀ K : ℕ, 0 ≤ g K := fun K => by
    dsimp [g]
    have hlogh_nn : 0 ≤ Real.log (h K) := by
      dsimp [h, monoNatEnvelope]
      set m : ℕ := sInf {b : ℕ | ∃ k ≥ 2 ^ K, Nat.floor (max 0 (f k)) = b}
      by_cases hm0 : m = 0
      · simp [hm0, min_eq_left (Real.exp_nonneg _)]
      · have h1m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
        exact Real.log_nonneg (le_min h1m (Real.one_le_exp (Real.sqrt_nonneg _)))
    have hδ_nn : 0 ≤ δ K := by dsimp [δ]; positivity
    positivity
  have hg_anti : ∀ K₁ K₂ : ℕ, K₀ ≤ K₁ → K₁ ≤ K₂ → g K₂ ≤ g K₁ := fun K₁ K₂ hK1 hle => by
    have hK1_pos : (0 : ℝ) < (K₁ : ℝ) := by
      exact_mod_cast (show 0 < K₁ by have := hK16_of K₁ hK1; omega)
    have hK_le : (K₁ : ℝ) ≤ (K₂ : ℝ) := by exact_mod_cast hle
    have ht1 : 2 * C_p * (δ K₂) ^ (1 - 1 / p) ≤ 2 * C_p * (δ K₁) ^ (1 - 1 / p) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hδ_pos K₂ (le_trans hK1 hle)).le (hδ_anti K₁ K₂ hK1 hle) h1mp_pos.le)
        (by positivity)
    have ht2 : 2 * C_tail * (2 : ℝ) ^ γ * (K₂ : ℝ) ^ (-γ) ≤
        2 * C_tail * (2 : ℝ) ^ γ * (K₁ : ℝ) ^ (-γ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hK1_pos hK_le (by linarith)) (by positivity)
    have ht3 : (2 * (16000 : ℝ) ^ 3 + 16) / (K₂ : ℝ) ≤ (2 * (16000 : ℝ) ^ 3 + 16) / (K₁ : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hK1_pos hK_le
    dsimp [g]; linarith
  have hshell : ∀ K : ℕ, K₀ ≤ K →
      dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K ≤ g K := by
    intro K hK
    set v : ℕ := K / 4
    have hK_fl : 2 * max (oddCPreExhaustionFloor c) K_base ≤ K := le_trans (le_max_right _ _) hK
    have hK_cap : K_cap ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
    have hK16 : 16000 ≤ K := hK16_of K hK
    have hv1 : 1 ≤ v := by omega
    have hKv : max (oddCPreExhaustionFloor c) K_base + v ≤ K := by omega
    let g_K : ℕ → ℝ := fun _ => (⌊h K⌋₊ : ℝ)
    have hgK_mono : Monotone g_K := monotone_const
    have hshell_sub :
        dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K ≤
        dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) g_K) K := by
      unfold dyadicShellDensity dyadicShell
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Finset.card_le_card fun n hn => by
        rw [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
        refine ⟨hn.1, hn.2.1, ?_⟩
        have hfl_le : (⌊h K⌋₊ : ℝ) ≤ h K :=
          Nat.floor_le (le_trans (Real.exp_pos 4).le (le_trans hX₁_e4 (hh_ge_X1 K hK)))
        have hh_le_env : h K ≤ monoNatEnvelope f n :=
          le_trans (min_le_left _ _) (hmono_env hn.1.1)
        have hmem_orig : n ∈ OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f := hn.2
        rw [collatzExceptionalSetC_natCast_eq] at hmem_orig
        have hle_env : monoNatEnvelope f n ≤ max 0 (f n) := by
          unfold monoNatEnvelope
          have hinf : sInf {b : ℕ | ∃ k ≥ n, Nat.floor (max 0 (f k)) = b} ≤
              Nat.floor (max 0 (f n)) := Nat.sInf_le ⟨n, le_rfl, rfl⟩
          exact le_trans (by exact_mod_cast hinf) (Nat.floor_le (le_max_left 0 (f n)))
        have hmin_ge1 : (1 : ℝ) ≤ (collatzOrbitMinC c n : ℝ) := by
          obtain ⟨t, ht⟩ := Nat.sInf_mem (⟨n, 0, rfl⟩ :
            (Set.range (fun t : ℕ => Nat.iterate (collatzShortcutC c) t n)).Nonempty)
          have h1 : 1 ≤ collatzOrbitMinC c n := by
            unfold collatzOrbitMinC; rw [← ht]; exact collatzShortcutC_iterate_pos c t hn.2.1
          exact_mod_cast h1
        rw [collatzOrbitAbsMinC_natCast_eq]
        exact lt_of_le_of_lt (le_trans hfl_le hh_le_env)
          (lt_of_le_of_lt hle_env (max_lt (by linarith) hmem_orig.2))
    have hlog_all : ∀ a < v,
        logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) g_K)
          (2 ^ (K - a + 1) - 1) ≤ δ K := fun a ha => by
      have hN_ge_half : 2 ^ (K / 2) ≤ 2 ^ (K - a + 1) - 1 := by
        have h1 : 2 ^ (K / 2 + 1) ≤ 2 ^ (K - a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 2 ^ (K / 2) + 1 ≤ 2 ^ (K / 2 + 1) := by
          rw [pow_succ']; have := Nat.one_le_pow (K / 2) 2 (by decide); omega
        omega
      have hh_pos : 0 < h K := lt_of_lt_of_le (Real.exp_pos 4) (le_trans hX₁_e4 (hh_ge_X1 K hK))
      have hh_ge1 : 1 ≤ h K := by
        linarith [Real.add_one_le_exp (4 : ℝ), le_trans hX₁_e4 (hh_ge_X1 K hK)]
      have hN_ge_ceil : ⌈(h K) ^ α⌉₊ + 1 ≤ 2 ^ (K - a + 1) - 1 := by
        have hh_pow : (h K) ^ α ≤ Real.exp (α * Real.sqrt (K : ℝ)) := by
          calc (h K) ^ α ≤ (Real.exp (Real.sqrt (K : ℝ))) ^ α :=
                Real.rpow_le_rpow hh_pos.le (min_le_right _ _) (by linarith)
            _ = Real.exp (α * Real.sqrt (K : ℝ)) := by rw [← Real.exp_mul, mul_comm]
        have hceil_lt : (⌈(h K) ^ α⌉₊ : ℝ) < (h K) ^ α + 1 :=
          Nat.ceil_lt_add_one (Real.rpow_nonneg hh_pos.le _)
        have hR : (⌈(h K) ^ α⌉₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (K / 2) :=
          le_trans (by linarith) (hKcap K hK_cap)
        exact le_trans (by exact_mod_cast hR) hN_ge_half
      have hr := hlog_rate (h K) (hh_ge_X1 K hK) (2 ^ (K - a + 1) - 1) hN_ge_ceil
      have hlog_pref_le : 2 * logNorm ⌈(h K) ^ α⌉₊ / logNorm (2 ^ (K - a + 1) - 1) ≤
          C₂ / Real.sqrt (K : ℝ) := by
        have hnum : logNorm ⌈(h K) ^ α⌉₊ ≤ 2 * (α + 1) * Real.sqrt (K : ℝ) := by
          have hlog_h : Real.log (h K) ≤ Real.sqrt (K : ℝ) := by
            have := Real.log_le_log hh_pos (min_le_right (monoNatEnvelope f (2 ^ K)) _)
            rwa [Real.log_exp] at this
          have hpow_ge1 : 1 ≤ (h K) ^ α := Real.one_le_rpow hh_ge1 (by linarith)
          have hceil_le : (⌈(h K) ^ α⌉₊ : ℝ) ≤ 2 * (h K) ^ α := by
            linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg hh_pos.le α)]
          have hsq1 : 1 ≤ Real.sqrt (K : ℝ) :=
            Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ K by omega))
          calc logNorm ⌈(h K) ^ α⌉₊
              ≤ 1 + Real.log (⌈(h K) ^ α⌉₊ : ℝ) :=
                logNorm_le_one_add_log (by exact_mod_cast hpow_ge1.trans (Nat.le_ceil _))
            _ ≤ 1 + Real.log (2 * (h K) ^ α) := by
                linarith [Real.log_le_log (by positivity : (0 : ℝ) < (⌈(h K) ^ α⌉₊ : ℝ)) hceil_le]
            _ = 1 + Real.log 2 + α * Real.log (h K) := by
                rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hh_pos]; ring
            _ ≤ 2 * (α + 1) * Real.sqrt (K : ℝ) := by nlinarith [polylog_log2_le_one]
        have hden : (K : ℝ) / 5 ≤ logNorm (2 ^ (K - a + 1) - 1) := by
          have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
          have h2h : (2 : ℝ) ^ (K / 2) ≤ ((2 ^ (K - a + 1) - 1 : ℕ) : ℝ) := by
            exact_mod_cast hN_ge_half
          calc (K : ℝ) / 5 ≤ ((K / 2 : ℕ) : ℝ) * Real.log 2 := by
                have hdiv : (K : ℝ) ≤ 2 * ((K / 2 : ℕ) : ℝ) + 1 := by
                  exact_mod_cast (show K ≤ 2 * (K / 2) + 1 by omega)
                have hKR : (16000 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK16
                nlinarith
            _ = Real.log ((2 : ℝ) ^ (K / 2)) := (Real.log_pow 2 (K / 2)).symm
            _ ≤ Real.log ((2 ^ (K - a + 1) - 1 : ℕ) : ℝ) := Real.log_le_log (by positivity) h2h
            _ ≤ logNorm (2 ^ (K - a + 1) - 1) :=
                log_le_logNorm (le_trans (Nat.one_le_pow _ _ (by decide)) hN_ge_half)
        have hsqK : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) := Real.mul_self_sqrt (by positivity)
        have hsq_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < K by omega))
        calc 2 * logNorm ⌈(h K) ^ α⌉₊ / logNorm (2 ^ (K - a + 1) - 1)
            ≤ (2 * (2 * (α + 1) * Real.sqrt (K : ℝ))) / ((K : ℝ) / 5) :=
              div_le_div₀ (by positivity) (by linarith [hnum]) (by positivity) hden
          _ = C₂ / Real.sqrt (K : ℝ) := by
              have hid : 2 * (2 * (α + 1) * Real.sqrt (K : ℝ)) /
                  ((Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ)) / 5) = C₂ / Real.sqrt (K : ℝ) := by
                dsimp [C₂]; field_simp [hsq_pos.ne']; ring
              simpa only [hsqK] using hid
      dsimp [δ]; linarith
    have ht := (hlp hc_odd hc3).1 g_K hgK_mono K v hv1 hKv (δ K) (hδ_pos K hK) hlog_all
    have hrem1 := polylog_pow_rem_le_inv hK16
    have hrem2 := polylog_quarter_tail_le_inv hK16
    have htail_g : ((K - v : ℕ) : ℝ) ^ (-γ) ≤ (2 : ℝ) ^ γ * (K : ℝ) ^ (-γ) := by
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
      have hhalf : (K : ℝ) / 2 ≤ ((K - v : ℕ) : ℝ) := by
        have : K ≤ 2 * (K - v) := by omega
        have : (K : ℝ) ≤ 2 * ((K - v : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      calc ((K - v : ℕ) : ℝ) ^ (-γ) ≤ ((K : ℝ) / 2) ^ (-γ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by linarith)
        _ = (2 : ℝ) ^ γ * (K : ℝ) ^ (-γ) := by
            rw [div_eq_mul_inv, Real.mul_rpow hK_pos.le (by norm_num),
              Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]
    refine hshell_sub.trans (ht.trans ?_)
    have hmul_tail := mul_le_mul_of_nonneg_left htail_g hCtail_pos.le
    dsimp [g, v] at hrem1 hrem2 hmul_tail ⊢
    rw [show (2 - p) / (128 * p ^ 2) = γ from rfl]
    have hcomb_rem : 2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - K / 4) / 2000)) + 2 / (2 : ℝ) ^ (K / 4) ≤
        (2 * (16000 : ℝ) ^ 3 + 16) / (K : ℝ) := by
      have h1 : 2 * ((16000 : ℝ) ^ 3 / (K : ℝ)) + 16 / (K : ℝ) =
          (2 * (16000 : ℝ) ^ 3 + 16) / (K : ℝ) := by ring
      linarith
    linarith
  exact ⟨hshell, quantitative_dyadic_shell_to_finite_natDensity_bound
    (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K₀ g hg_nn hg_anti hshell⟩

/-! ## 3. Unconditional `O(1 / (log N)^η)` Rates for `f(n) = exp((log n)^τ)` -/

private lemma monoNatEnvelope_exp_log_rpow_lower {τ : ℝ} (hτ_pos : 0 < τ) (hτ_half : τ ≤ 1 / 2)
    {K : ℕ} (hK_ge : 16000 ≤ K) (hK_lb : (2 : ℝ) ≤ ((K : ℝ) * Real.log 2) ^ τ) :
    let f : ℕ → ℝ := fun n => Real.exp ((Real.log (n : ℝ)) ^ τ)
    let h : ℝ := min (monoNatEnvelope f (2 ^ K)) (Real.exp (Real.sqrt (K : ℝ)))
    (1 / 2 : ℝ) * ((K : ℝ) * Real.log 2) ^ τ ≤ Real.log h := by
  intro f h
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hf_eq : f (2 ^ K) = Real.exp (((K : ℝ) * Real.log 2) ^ τ) := by
    simp [f, Real.log_pow]
  have hpow_ge2 : (2 : ℝ) ≤ Real.exp (((K : ℝ) * Real.log 2) ^ τ) :=
    h2e.trans (Real.exp_le_exp.mpr (by linarith))
  have hf_le_h : (1 / 2 : ℝ) * Real.exp (((K : ℝ) * Real.log 2) ^ τ) ≤ h := by
    refine le_min ?_ ?_
    · have hne : {b : ℕ | ∃ k ≥ 2 ^ K, Nat.floor (max 0 (f k)) = b}.Nonempty :=
        ⟨Nat.floor (max 0 (f (2 ^ K))), 2 ^ K, le_rfl, rfl⟩
      obtain ⟨k, hk_ge, hk_eq⟩ := Nat.sInf_mem hne
      have hfl_ge : Nat.floor (f (2 ^ K)) ≤ sInf {b : ℕ | ∃ k ≥ 2 ^ K, Nat.floor (max 0 (f k)) = b} := by
        rw [← hk_eq]
        refine Nat.floor_mono (le_trans ?_ (le_max_right 0 (f k)))
        exact Real.exp_le_exp.mpr (Real.rpow_le_rpow
          (Real.log_nonneg (by exact_mod_cast Nat.one_le_pow K 2 (by decide)))
          (Real.log_le_log (by positivity) (by exact_mod_cast hk_ge)) hτ_pos.le)
      have henv_ge : (Nat.floor (f (2 ^ K)) : ℝ) ≤ monoNatEnvelope f (2 ^ K) := by
        unfold monoNatEnvelope; exact_mod_cast hfl_ge
      have hsub1 : f (2 ^ K) - 1 < (Nat.floor (f (2 ^ K)) : ℝ) := by
        linarith [Nat.lt_floor_add_one (f (2 ^ K))]
      rw [hf_eq] at henv_ge hsub1
      linarith
    · have h1 : (K : ℝ) * Real.log 2 ≤ (K : ℝ) := by nlinarith [polylog_log2_le_one]
      have hle_sqrt : ((K : ℝ) * Real.log 2) ^ τ ≤ Real.sqrt (K : ℝ) :=
        calc ((K : ℝ) * Real.log 2) ^ τ ≤ (K : ℝ) ^ τ :=
              Real.rpow_le_rpow (by positivity) h1 hτ_pos.le
          _ ≤ (K : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ K by omega)) hτ_half
          _ = Real.sqrt (K : ℝ) := (Real.sqrt_eq_rpow _).symm
      exact (by linarith [Real.exp_pos (((K : ℝ) * Real.log 2) ^ τ)] :
        (1 / 2 : ℝ) * Real.exp (((K : ℝ) * Real.log 2) ^ τ) ≤ Real.exp (((K : ℝ) * Real.log 2) ^ τ)).trans
        (Real.exp_le_exp.mpr hle_sqrt)
  have hlog_half : -(1 : ℝ) ≤ Real.log (1 / 2 : ℝ) := by
    rw [one_div, Real.log_inv]; linarith [polylog_log2_le_one]
  have hstep := Real.log_le_log (by positivity) hf_le_h
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hstep
  linarith

/-- **Unconditional Polynomial-in-`log N` Rate for `f(n) = exp((log n)^τ)` (`τ ∈ (0, 1/2]`):**
For every odd `c : ℕ` (`c % 3 ≠ 0`), every `p ∈ (1, 2)`, and every `τ ∈ (0, 1/2]`, yields explicit
`N₀ ≥ 16`, `C_eff > 0`, and `η ∈ (0, 1]` such that
`natDensity (collatzExceptionalSetC (c : ℤ) (fun n => exp ((log n)^τ))) N ≤ C_eff / (log N)^η`
for all `N ≥ N₀`. -/
theorem odd_c_subexp_tau_polylog_nat_density_rate
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2)
    (τ : ℝ) (hτ_pos : 0 < τ) (hτ_half : τ ≤ 1 / 2) :
    let f : ℕ → ℝ := fun n => Real.exp ((Real.log (n : ℝ)) ^ τ)
    ∃ (N₀ : ℕ) (C_eff η : ℝ), 16 ≤ N₀ ∧ 0 < C_eff ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ N : ℕ, N₀ ≤ N →
        natDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) N ≤
          C_eff / (Real.log (N : ℝ)) ^ η := by
  intro f
  have hf_tend : Filter.Tendsto f Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_rpow_atTop hτ_pos).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  obtain ⟨K₀, C_p, C_tail, C₁, C₂, β, hK₀16, hCp, hCtail, hC₁, hC₂, hβ, _, hnat⟩ :=
    odd_c_explicit_critical_lp_finite_N_nat_density_rate hc_odd hc3 p hp1 hp2 f hf_tend
  let γ : ℝ := (2 - p) / (128 * p ^ 2)
  have hγ_pos : 0 < γ := div_pos (by linarith) (by positivity)
  have hγ_le1 : γ ≤ 1 := by
    dsimp [γ]; rw [div_le_one (by positivity)]; nlinarith
  have h1mp_pos : 0 < 1 - 1 / p := by
    have : 1 / p < 1 := (div_lt_one (by linarith)).mpr hp1
    linarith
  let γ_δ : ℝ := min (β * τ) (1 / 2)
  have hγδ_pos : 0 < γ_δ := lt_min (mul_pos hβ hτ_pos) (by norm_num)
  let η : ℝ := min ((1 - 1 / p) * γ_δ) γ
  have hη_pos : 0 < η := lt_min (mul_pos h1mp_pos hγδ_pos) hγ_pos
  have hη_le1 : η ≤ 1 := (min_le_right _ _).trans hγ_le1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_δ : ℝ := (2 : ℝ) ^ β * C₁ * (Real.log 2) ^ (-(β * τ)) + C₂
  have hCδ_pos : 0 < C_δ := by positivity
  let C_sh : ℝ :=
    2 * C_p * C_δ ^ (1 - 1 / p) + 2 * C_tail * (2 : ℝ) ^ γ + (2 * (16000 : ℝ) ^ 3 + 16)
  have hCsh_pos : 0 < C_sh := by positivity
  let K_τ : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / τ) / Real.log 2) + 16
  let K₁ : ℕ := max K₀ K_τ
  let N₀ : ℕ := max 16 (2 ^ (2 * K₁))
  let C_eff : ℝ := (2 * C_sh + 1) * (3 : ℝ) ^ η
  refine ⟨N₀, C_eff, η, le_max_left _ _, by positivity, hη_pos, hη_le1, fun N hN => ?_⟩
  have hN_pow : 2 ^ (2 * K₁) ≤ N := le_trans (le_max_right _ _) hN
  have hN_K0 : 2 ^ (2 * K₀) ≤ N :=
    (Nat.pow_le_pow_right (by decide) (by have := le_max_left K₀ K_τ; omega)).trans hN_pow
  set L := Nat.log 2 N
  set K := L / 2
  have hL_ge : 2 * K₁ ≤ L :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2)
      (by have := le_trans (le_max_left _ _) hN; omega)).mpr hN_pow
  have hK_ge : K₁ ≤ K := by omega
  have hK_K0 : K₀ ≤ K := le_trans (le_max_left _ _) hK_ge
  have hK_Kτ : K_τ ≤ K := le_trans (le_max_right _ _) hK_ge
  have hK16 : 16000 ≤ K := le_trans hK₀16 hK_K0
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  -- Lower bound `log (h K) ≥ (1 / 2) * (K * log 2)^τ`
  have hK_lb : (2 : ℝ) ≤ ((K : ℝ) * Real.log 2) ^ τ := by
    have h1 : (2 : ℝ) ^ (1 / τ) / Real.log 2 ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((2 : ℝ) ^ (1 / τ) / Real.log 2) ≤ K))
    have h2 : (2 : ℝ) ^ (1 / τ) ≤ (K : ℝ) * Real.log 2 := (div_le_iff₀ hlog2_pos).mp h1
    calc (2 : ℝ) = ((2 : ℝ) ^ (1 / τ)) ^ τ := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hτ_pos.ne', Real.rpow_one]
      _ ≤ ((K : ℝ) * Real.log 2) ^ τ := Real.rpow_le_rpow (by positivity) h2 hτ_pos.le
  let hK_val : ℝ := min (monoNatEnvelope f (2 ^ K)) (Real.exp (Real.sqrt (K : ℝ)))
  have hlogh_lb : (1 / 2 : ℝ) * ((K : ℝ) * Real.log 2) ^ τ ≤ Real.log hK_val :=
    monoNatEnvelope_exp_log_rpow_lower hτ_pos hτ_half hK16 hK_lb
  -- Bound `δ K ≤ C_δ * K ^ (-γ_δ)`
  let δK : ℝ := C₁ * (Real.log hK_val) ^ (-β) + C₂ / Real.sqrt (K : ℝ)
  have hδK_nn : 0 ≤ δK := by
    have hlogh_pos : 0 < Real.log hK_val := lt_of_lt_of_le (by positivity) hlogh_lb
    dsimp [δK]; positivity
  have hδK_le : δK ≤ C_δ * (K : ℝ) ^ (-γ_δ) := by
    have ht1 : C₁ * (Real.log hK_val) ^ (-β) ≤
        (2 : ℝ) ^ β * C₁ * (Real.log 2) ^ (-(β * τ)) * (K : ℝ) ^ (-γ_δ) := by
      have h1 : (Real.log hK_val) ^ (-β) ≤
          ((1 / 2 : ℝ) * ((K : ℝ) * Real.log 2) ^ τ) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlogh_lb (by linarith)
      have h2 : ((1 / 2 : ℝ) * ((K : ℝ) * Real.log 2) ^ τ) ^ (-β) =
          (2 : ℝ) ^ β * (Real.log 2) ^ (-(β * τ)) * (K : ℝ) ^ (-(β * τ)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity),
          one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg,
          ← Real.rpow_mul (by positivity), mul_comm (K : ℝ) (Real.log 2),
          Real.mul_rpow hlog2_pos.le hK_pos.le]
        ring_nf
      have h3 : (K : ℝ) ^ (-(β * τ)) ≤ (K : ℝ) ^ (-γ_δ) :=
        Real.rpow_le_rpow_of_exponent_le hK_ge1
          (by have := min_le_left (β * τ) (1 / 2); linarith)
      calc C₁ * (Real.log hK_val) ^ (-β)
          ≤ C₁ * ((2 : ℝ) ^ β * (Real.log 2) ^ (-(β * τ)) * (K : ℝ) ^ (-γ_δ)) :=
            mul_le_mul_of_nonneg_left (h1.trans (h2.le.trans
              (mul_le_mul_of_nonneg_left h3 (by positivity)))) hC₁.le
        _ = (2 : ℝ) ^ β * C₁ * (Real.log 2) ^ (-(β * τ)) * (K : ℝ) ^ (-γ_δ) := by ring
    have ht2 : C₂ / Real.sqrt (K : ℝ) ≤ C₂ * (K : ℝ) ^ (-γ_δ) := by
      rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hK_pos.le]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hK_ge1
          (by have := min_le_right (β * τ) (1 / 2); linarith)) hC₂.le
    dsimp [δK, C_δ]; linarith
  -- Bound each term of `g K` by `... * K ^ (-η)`
  have hg1 : 2 * C_p * δK ^ (1 - 1 / p) ≤ 2 * C_p * C_δ ^ (1 - 1 / p) * (K : ℝ) ^ (-η) := by
    have h1 : δK ^ (1 - 1 / p) ≤ C_δ ^ (1 - 1 / p) * (K : ℝ) ^ (-((1 - 1 / p) * γ_δ)) := by
      calc δK ^ (1 - 1 / p) ≤ (C_δ * (K : ℝ) ^ (-γ_δ)) ^ (1 - 1 / p) :=
            Real.rpow_le_rpow hδK_nn hδK_le h1mp_pos.le
        _ = C_δ ^ (1 - 1 / p) * (K : ℝ) ^ ((-γ_δ) * (1 - 1 / p)) := by
            rw [Real.mul_rpow hCδ_pos.le (by positivity), ← Real.rpow_mul hK_pos.le]
        _ = C_δ ^ (1 - 1 / p) * (K : ℝ) ^ (-((1 - 1 / p) * γ_δ)) := by ring_nf
    have h2 : (K : ℝ) ^ (-((1 - 1 / p) * γ_δ)) ≤ (K : ℝ) ^ (-η) :=
      Real.rpow_le_rpow_of_exponent_le hK_ge1
        (by have := min_le_left ((1 - 1 / p) * γ_δ) γ; linarith)
    calc 2 * C_p * δK ^ (1 - 1 / p)
        ≤ 2 * C_p * (C_δ ^ (1 - 1 / p) * (K : ℝ) ^ (-η)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
            (by positivity)
      _ = 2 * C_p * C_δ ^ (1 - 1 / p) * (K : ℝ) ^ (-η) := by ring
  have hg2 : 2 * C_tail * (2 : ℝ) ^ γ * (K : ℝ) ^ (-γ) ≤
      2 * C_tail * (2 : ℝ) ^ γ * (K : ℝ) ^ (-η) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hK_ge1
        (by have := min_le_right ((1 - 1 / p) * γ_δ) γ; linarith))
      (by positivity)
  have hg3 : (2 * (16000 : ℝ) ^ 3 + 16) / (K : ℝ) ≤
      (2 * (16000 : ℝ) ^ 3 + 16) * (K : ℝ) ^ (-η) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (K : ℝ)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hK_ge1 (by linarith)) (by positivity)
  have htail_K : (1 / 2 : ℝ) ^ (L - K) ≤ (K : ℝ) ^ (-η) := by
    have h1 : (1 / 2 : ℝ) ^ (L - K) ≤ (1 / 2 : ℝ) ^ K :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact h1.trans (polylog_half_pow_le_rpow_neg (by omega) hη_le1)
  -- Compare `Real.log N ≤ 3 * K`
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by have := le_trans (le_max_left _ _) hN; omega))
  have hlogN_le_3K : Real.log (N : ℝ) ≤ 3 * (K : ℝ) := by
    have hN_lt : (N : ℝ) < (2 : ℝ) ^ (L + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    have h1 := Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) hN_lt.le
    rw [Real.log_pow] at h1
    have hL1_3K : ((L + 1 : ℕ) : ℝ) ≤ 3 * (K : ℝ) := by exact_mod_cast (show L + 1 ≤ 3 * K by omega)
    nlinarith [polylog_log2_le_one]
  have hK_neg_le : (K : ℝ) ^ (-η) ≤ (3 : ℝ) ^ η / (Real.log (N : ℝ)) ^ η := by
    have h1 : (3 * (K : ℝ)) ^ (-η) ≤ (Real.log (N : ℝ)) ^ (-η) :=
      Real.rpow_le_rpow_of_nonpos hlogN_pos hlogN_le_3K (by linarith)
    rw [Real.mul_rpow (by norm_num) hK_pos.le, Real.rpow_neg (by norm_num),
      Real.rpow_neg hlogN_pos.le] at h1
    have h3_pos : (0 : ℝ) < (3 : ℝ) ^ η := by positivity
    calc (K : ℝ) ^ (-η) = (3 : ℝ) ^ η * (((3 : ℝ) ^ η)⁻¹ * (K : ℝ) ^ (-η)) := by
          field_simp [h3_pos.ne']
      _ ≤ (3 : ℝ) ^ η * ((Real.log (N : ℝ)) ^ η)⁻¹ := mul_le_mul_of_nonneg_left h1 h3_pos.le
      _ = (3 : ℝ) ^ η / (Real.log (N : ℝ)) ^ η := (div_eq_mul_inv _ _).symm
  have hnat_K := hnat N hN_K0
  dsimp only [hK_val, δK, γ] at hg1 hg2 hg3
  have hcomb : 2 * (2 * C_p * δK ^ (1 - 1 / p) + 2 * C_tail * (2 : ℝ) ^ γ * (K : ℝ) ^ (-γ) +
      (2 * (16000 : ℝ) ^ 3 + 16) / (K : ℝ)) + (1 / 2 : ℝ) ^ (L - K) ≤
      (2 * C_sh + 1) * (K : ℝ) ^ (-η) := by
    dsimp [C_sh]; linarith
  have hfin : (2 * C_sh + 1) * (K : ℝ) ^ (-η) ≤ C_eff / (Real.log (N : ℝ)) ^ η := by
    calc (2 * C_sh + 1) * (K : ℝ) ^ (-η)
        ≤ (2 * C_sh + 1) * ((3 : ℝ) ^ η / (Real.log (N : ℝ)) ^ η) :=
          mul_le_mul_of_nonneg_left hK_neg_le (by positivity)
      _ = C_eff / (Real.log (N : ℝ)) ^ η := by dsimp [C_eff]; ring
  exact hnat_K.trans (hcomb.trans hfin)

/-- **Unconditional `O(1 / (log N)^η)` Rate for `f(n) = exp((log n)^(1/4))`:**
Specialises `odd_c_subexp_tau_polylog_nat_density_rate` to `τ = 1/4` and `p = 3/2`
(`1 - 1/p = 1/3`, `γ = 1/576`). -/
theorem odd_c_subexp_quarter_polylog_nat_density_rate
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    let f : ℕ → ℝ := fun n => Real.exp ((Real.log (n : ℝ)) ^ (1 / 4 : ℝ))
    ∃ (N₀ : ℕ) (C_eff η : ℝ), 16 ≤ N₀ ∧ 0 < C_eff ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ N : ℕ, N₀ ≤ N →
        natDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) N ≤
          C_eff / (Real.log (N : ℝ)) ^ η :=
  odd_c_subexp_tau_polylog_nat_density_rate hc_odd hc3 (3 / 2) (by norm_num) (by norm_num)
    (1 / 4) (by norm_num) (by norm_num)

/-- Every polynomial-in-`log N` rate `C_eff / (log N)^η` (`η > 0`) eventually dominates every
iterated-logarithm rate `1 / (log (log N))^r` (`r ≥ 1`) from `PT #256`. -/
theorem polylog_rate_dominates_loglog_rate {C_eff η : ℝ} (hC : 0 < C_eff) (hη : 0 < η)
    (r : ℕ) (hr : 1 ≤ r) :
    ∀ᶠ N : ℕ in Filter.atTop,
      C_eff / (Real.log (N : ℝ)) ^ η ≤ 1 / (Real.log (Real.log (N : ℝ))) ^ r := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (r : ℝ) hη).tendsto_div_nhds_zero
  have hcomp : Filter.Tendsto
      (fun N : ℕ => (Real.log (Real.log (N : ℝ))) ^ (r : ℝ) / (Real.log (N : ℝ)) ^ η)
      Filter.atTop (nhds 0) :=
    h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hev1 : ∀ᶠ N : ℕ in Filter.atTop,
      (Real.log (Real.log (N : ℝ))) ^ (r : ℝ) / (Real.log (N : ℝ)) ^ η < 1 / C_eff :=
    hcomp.eventually (Iio_mem_nhds (by positivity))
  have hev2 : ∀ᶠ N : ℕ in Filter.atTop, 16 ≤ N := Filter.eventually_atTop.mpr ⟨16, fun _ h => h⟩
  filter_upwards [hev1, hev2] with N hlt hN16
  have hlogN_gt_e : Real.exp 1 < Real.log (N : ℝ) := by
    have h16 : (2.72 : ℝ) < Real.log 16 := by
      have h := Real.log_two_gt_d9
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
      norm_num; linarith
    have hN_R : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    linarith [Real.exp_one_lt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 16) hN_R]
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_trans (Real.exp_pos 1) hlogN_gt_e
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) :=
    Real.log_pos (lt_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hlogN_gt_e)
  rw [Real.rpow_natCast] at hlt
  have hmul : (Real.log (Real.log (N : ℝ))) ^ r * C_eff ≤ (Real.log (N : ℝ)) ^ η := by
    have := (div_le_div_iff₀ (by positivity : (0 : ℝ) < (Real.log (N : ℝ)) ^ η) hC).mp hlt.le
    linarith
  have _ : 1 ≤ r := hr
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-! ## 4. Principal Zero-Premise Verification Bundle (`PT #300`) -/

/-- **Principal Zero-Premise Verification Bundle (`PT #300`):**
Unites unconditional finite-`N` polynomial-in-`log N` natural-density-`1` rates
`natDensity(E_c(exp((log n)^τ)), N) ≤ C_eff / (log N)^η` for every odd `c : ℕ` (`3 ∤ c`),
every `p ∈ (1, 2)`, and every `τ ∈ (0, 1/2]`; the `τ = 1/4, p = 3/2` specialisation; its
strict dominance over `PT #256`'s `O_r(1 / (log (log N))^r)` rates; `3x + 5` trap-cycle
witnesses `{1, 19, 23}` (and `{1, 5, 19, 23}` periodic seeds); `c = 3` degeneracy; and
`collatz_conjecture_closed = false`. -/
theorem odd_c_quant_polylog_subexp_nat_density_rate_core :
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
      ∀ (p : ℝ), 1 < p → p < 2 → ∀ (τ : ℝ), 0 < τ → τ ≤ 1 / 2 →
        let f : ℕ → ℝ := fun n => Real.exp ((Real.log (n : ℝ)) ^ τ)
        ∃ (N₀ : ℕ) (C_eff η : ℝ), 16 ≤ N₀ ∧ 0 < C_eff ∧ 0 < η ∧ η ≤ 1 ∧
          ∀ N : ℕ, N₀ ≤ N →
            natDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) N ≤
              C_eff / (Real.log (N : ℝ)) ^ η) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
      let f : ℕ → ℝ := fun n => Real.exp ((Real.log (n : ℝ)) ^ (1 / 4 : ℝ))
      ∃ (N₀ : ℕ) (C_eff η : ℝ), 16 ≤ N₀ ∧ 0 < C_eff ∧ 0 < η ∧ η ≤ 1 ∧
        (∀ N : ℕ, N₀ ≤ N →
          natDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) N ≤
            C_eff / (Real.log (N : ℝ)) ^ η) ∧
        (∀ (r : ℕ), 1 ≤ r →
          ∀ᶠ N : ℕ in Filter.atTop,
            C_eff / (Real.log (N : ℝ)) ^ η ≤ 1 / (Real.log (Real.log (N : ℝ))) ^ r)) ∧
    (∀ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop Filter.atTop →
      collatzOrbitAbsMinC 5 1 ≤ 1 ∧ collatzOrbitAbsMinC 5 19 ≤ 19 ∧
      collatzOrbitAbsMinC 5 23 ≤ 23 ∧
      ((collatzShortcutInt 5)^[3] 1 = 1 ∧ (collatzShortcutInt 5)^[5] 19 = 19 ∧
        (collatzShortcutInt 5)^[5] 23 = 23) ∧
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → collatzOrbitAbsMinC 5 n ≤ 23 →
        (collatzOrbitAbsMinC 5 n : ℝ) < f n) ∧
    (1 ∈ periodicSeedSetC 5 ∧ 5 ∈ periodicSeedSetC 5 ∧
      19 ∈ periodicSeedSetAboveC 5 ∧ 23 ∈ periodicSeedSetAboveC 5) ∧
    (symRepAtC 5 13 13 0 1 ≠ 0 ∧ symRepAtC 3 13 13 0 ((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) = 0) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun hc_odd hc3 p hp1 hp2 τ hτ_pos hτ_half =>
     odd_c_subexp_tau_polylog_nat_density_rate hc_odd hc3 p hp1 hp2 τ hτ_pos hτ_half,
   fun hc_odd hc3 =>
     let ⟨N₀, C_eff, η, hN₀, hC, hη, hη1, hbd⟩ :=
       odd_c_subexp_quarter_polylog_nat_density_rate hc_odd hc3
     ⟨N₀, C_eff, η, hN₀, hC, hη, hη1, hbd, fun r hr => polylog_rate_dominates_loglog_rate hC hη r hr⟩,
   five_trap_witnesses_compatible_with_nat_density_one,
   five_periodic_seed_witnesses_and_frontier_compatibility.1,
   ⟨proposition_117_five_trap_and_c3_witness.2.2.1.1,
    proposition_117_five_trap_and_c3_witness.2.2.1.2⟩,
   ⟨false, rfl⟩⟩

end
end PostTaoBridge.OddCQuantPolyLogSubexpNatDensityRateCore

/- APAF Bioinformatics | OddCQuantPolyLogSubexpNatDensityRateCore.lean | Approved | 2026-12-27 -/
